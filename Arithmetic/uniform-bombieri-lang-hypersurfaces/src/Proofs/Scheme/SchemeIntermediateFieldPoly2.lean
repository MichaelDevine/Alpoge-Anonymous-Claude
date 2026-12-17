module
public import Mathlib
public import Proofs.NumberField.NumberFieldDerivationKaehler

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace aux_sym_5167.V.aux_sym_956

@[reducible] noncomputable def schemeDef_31 {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X] : Algebra k X.functionField :=
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  ((X.germToFunctionField ⊤).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)).toAlgebra

private theorem aux_lem_16815 (A : Type) [CommRing A] [IsDomain A] {σ : Type}
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (t : A) (ht : t ∈ 𝒜 1)
    (aux_sym_9449 : t ≠ 0) : IsIntegral (Proj 𝒜) := by
  have hrel : ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ (⊥ : HomogeneousIdeal 𝒜) := by
    intro h
    apply aux_sym_9449
    have : t ∈ HomogeneousIdeal.irrelevant 𝒜 := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne 𝒜 ht one_ne_zero]
    have h2 : t ∈ (⊥ : HomogeneousIdeal 𝒜).toIdeal := h this
    simpa using h2
  have hprime : (⊥ : HomogeneousIdeal 𝒜).toIdeal.IsPrime := by
    simpa using (Ideal.isPrime_bot : (⊥ : Ideal A).IsPrime)
  let η : ProjectiveSpectrum 𝒜 := ⟨⊥, hprime, hrel⟩
  have : IrreducibleSpace (Proj 𝒜) := by
    have hc : closure ({η} : Set (ProjectiveSpectrum 𝒜)) = Set.univ := by
      refine Set.eq_univ_of_forall fun y => ?_
      rw [← ProjectiveSpectrum.le_iff_mem_closure]
      exact (ProjectiveSpectrum.as_ideal_le_as_ideal 𝒜 η y).mp bot_le
    have hi := (isIrreducible_singleton (x := η)).closure
    rw [hc] at hi
    exact (irreducibleSpace_def _).mpr hi
  have : ∀ x : Proj 𝒜, _root_.IsReduced ((Proj 𝒜).presheaf.stalk x) := fun x => by
    have : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
    have e := (Proj.stalkIso 𝒜 x).commRingCatIsoToRingEquiv
    have : _root_.IsReduced
        (HomogeneousLocalization.AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal) :=
      isReduced_of_injective
        (algebraMap (HomogeneousLocalization.AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal)
          (Localization.AtPrime x.asHomogeneousIdeal.toIdeal))
        (fun _ _ h => HomogeneousLocalization.val_injective _ h)
    exact isReduced_of_injective e.toRingHom e.injective
  have : IsReduced (Proj 𝒜) := isReduced_of_isReduced_stalk _
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private noncomputable def polyRingHomAlgHomDef_7 {k A K : Type} [Field k] [CommRing A] [Algebra k A] [Field K]
    [Algebra k K] (φ : A →ₐ[k] Polynomial K) : A →+* K :=
  (Polynomial.evalRingHom 1).comp φ.toRingHom

private theorem poly_eq_of_submodule_alg_hom_lem {k A K : Type} [Field k] [CommRing A] [Algebra k A]
    [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) (φ : A →ₐ[k] Polynomial K)
    (aux_sym_8921 : ∀ d, ∀ a ∈ 𝒜 d, ∃ c : K, φ a = Polynomial.monomial d c) {d : ℕ} {a : A}
    (ha : a ∈ 𝒜 d) : φ a = Polynomial.monomial d (polyRingHomAlgHomDef_7 φ a) := by
  obtain ⟨c, hc⟩ := aux_sym_8921 d a ha
  simp [polyRingHomAlgHomDef_7, hc]

private theorem ne_zero_of_poly_submodule_lem_2 {k A K : Type} [Field k] [CommRing A] [Algebra k A]
    [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) (φ : A →ₐ[k] Polynomial K)
    (hφ : Function.Injective φ) (aux_sym_8921 : ∀ d, ∀ a ∈ 𝒜 d, ∃ c : K, φ a = Polynomial.monomial d c)
    {d : ℕ} {a : A} (ha : a ∈ 𝒜 d) (ha0 : a ≠ 0) : polyRingHomAlgHomDef_7 φ a ≠ 0 := by
  intro h
  apply ha0
  apply hφ
  rw [poly_eq_of_submodule_alg_hom_lem 𝒜 φ aux_sym_8921 ha, h, map_zero, map_zero]

private noncomputable def polySubmoduleLocalizationDef_2 {k A K : Type} [Field k] [CommRing A] [Algebra k A]
    [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (φ : A →ₐ[k] Polynomial K)
    (s : A) (hs : IsUnit (polyRingHomAlgHomDef_7 φ s)) : HomogeneousLocalization.Away 𝒜 s →+* K :=
  (IsLocalization.Away.lift s hs).comp
    (algebraMap (HomogeneousLocalization.Away 𝒜 s) (Localization.Away s))

private theorem of_poly_submodule_lem_2 {k A K : Type} [Field k] [CommRing A] [Algebra k A]
    [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (φ : A →ₐ[k] Polynomial K)
    (s : A) (hs : IsUnit (polyRingHomAlgHomDef_7 φ s))
    (c : HomogeneousLocalization.NumDenSameDeg 𝒜 (Submonoid.powers s)) :
    polySubmoduleLocalizationDef_2 𝒜 φ s hs (HomogeneousLocalization.mk c) =
      polyRingHomAlgHomDef_7 φ c.num / polyRingHomAlgHomDef_7 φ c.den := by
  simp only [polySubmoduleLocalizationDef_2, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
  rw [IsLocalization.Away.lift, IsLocalization.lift_mk']
  simp [div_eq_mul_inv]
  exact Or.inl rfl

private theorem injective_of_poly_submodule_lem {k A K : Type} [Field k] [CommRing A] [Algebra k A]
    [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (φ : A →ₐ[k] Polynomial K)
    (hφ : Function.Injective φ) (aux_sym_8921 : ∀ d, ∀ a ∈ 𝒜 d, ∃ c : K, φ a = Polynomial.monomial d c)
    (s : A) (hs : IsUnit (polyRingHomAlgHomDef_7 φ s)) : Function.Injective (polySubmoduleLocalizationDef_2 𝒜 φ s hs) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective z
  rw [of_poly_submodule_lem_2, div_eq_zero_iff] at hz
  have hden : polyRingHomAlgHomDef_7 φ c.den ≠ 0 := by
    obtain ⟨n, hn⟩ := c.den_mem
    rw [← hn, map_pow]
    exact pow_ne_zero _ hs.ne_zero
  have hnum : (c.num : A) = 0 := by
    apply hφ
    rw [poly_eq_of_submodule_alg_hom_lem 𝒜 φ aux_sym_8921 c.num.2, hz.resolve_right hden, map_zero, map_zero]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mk, hnum, Localization.mk_zero, HomogeneousLocalization.val_zero]

private theorem scheme_submonoid_lem (A : Type) [CommRing A] {σ : Type} [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (s : A) {m : ℕ} (aux_sym_4595 : s ∈ 𝒜 m)
    (hm : 0 < m) (a : 𝒜 0) :
    (Proj 𝒜).presheaf.map (homOfLE le_top : Proj.basicOpen 𝒜 s ⟶ ⊤).op
        ((Proj.toSpecZero 𝒜).appTop ((Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv a)) =
      Proj.awayToSection 𝒜 s
        (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers s) a) := by
  have h1 : (Proj.awayι 𝒜 s aux_sym_4595 hm).appTop
      ((Proj.toSpecZero 𝒜).appTop ((Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv a)) =
        (Scheme.ΓSpecIso _).inv (HomogeneousLocalization.fromZeroRingHom 𝒜 _ a) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Proj.awayι_toSpecZero,
      ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  have h2 : ∀ w, (Proj.basicOpenToSpec 𝒜 s).appTop ((Proj.awayι 𝒜 s aux_sym_4595 hm).appTop w) =
      (Proj.basicOpen 𝒜 s).ι.appTop w := by
    intro w
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Proj.basicOpenIsoSpec_inv_ι,
      ← Category.assoc, ← Proj.basicOpenIsoSpec_hom 𝒜 s aux_sym_4595 hm, Iso.hom_inv_id,
      Category.id_comp]
  have h3 : ∀ z, (Proj.basicOpenToSpec 𝒜 s).appTop ((Scheme.ΓSpecIso _).inv z) =
      (Proj.basicOpen 𝒜 s).topIso.inv (Proj.awayToSection 𝒜 s z) := by
    intro z
    rw [← CommRingCat.comp_apply, Scheme.Hom.appTop, Proj.basicOpenToSpec_app_top]
    simp
    rfl
  have key := h2 ((Proj.toSpecZero 𝒜).appTop ((Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv a))
  rw [h1, h3] at key
  have aux_sym_4295 := congrArg (Proj.basicOpen 𝒜 s).topIso.hom key
  rw [Iso.inv_hom_id_apply] at aux_sym_4295
  rw [aux_sym_4295]
  change _ = ((Proj 𝒜).presheaf.map
    (homOfLE (x := (Proj.basicOpen 𝒜 s).ι ''ᵁ ⊤) le_top).op ≫
      (Proj 𝒜).presheaf.map (eqToHom (Proj.basicOpen 𝒜 s).ι_image_top.symm).op) _
  rw [← Functor.map_comp]
  rfl

private theorem of_poly_submodule_lem_3 (k A K : Type) [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    [IsIntegral (Proj 𝒜)] (φ : A →ₐ[k] Polynomial K) (hφ : Function.Injective φ)
    (aux_sym_8921 : ∀ d, ∀ a ∈ 𝒜 d, ∃ c : K, φ a = Polynomial.monomial d c)
    (hgen : ∀ y : K, ∃ d, ∃ a ∈ 𝒜 d, ∃ s ∈ 𝒜 d, (φ s).coeff d ≠ 0 ∧
      y = (φ a).coeff d / (φ s).coeff d) :
    let := schemeDef_31
      (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0))))
    Nonempty ((Proj 𝒜).functionField ≃ₐ[k] K) := by
  intro alg
  obtain ⟨x⟩ : Nonempty (Proj 𝒜) := inferInstance
  obtain ⟨a, ha, hax⟩ := SetLike.not_le_iff_exists.mp x.not_irrelevant_le
  obtain ⟨i, hi⟩ : ∃ i, GradedRing.proj 𝒜 i a ∉ x.asHomogeneousIdeal := by
    by_contra! h
    exact hax ((x.asHomogeneousIdeal.isHomogeneous.mem_iff).mpr h)
  have aux_sym_8999 : i ≠ 0 := by
    rintro rfl
    rw [(HomogeneousIdeal.mem_irrelevant_iff _ _).mp ha] at hi
    exact hi (zero_mem _)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero aux_sym_8999
  set s := GradedRing.proj 𝒜 (j + 1) a with h_step_18713
  have aux_sym_4595 : s ∈ 𝒜 (j + 1) := by
    rw [h_step_18713, GradedRing.proj_apply]
    exact SetLike.coe_mem _
  have hs0 : s ≠ 0 := fun h => hi (h ▸ zero_mem _)
  have aux_sym_10045 : IsUnit (polyRingHomAlgHomDef_7 φ s) := (ne_zero_of_poly_submodule_lem_2 𝒜 φ hφ aux_sym_8921 aux_sym_4595 hs0).isUnit
  have hxU : x ∈ Proj.basicOpen 𝒜 s := hi
  have : Nonempty (Proj.basicOpen 𝒜 s) := ⟨⟨x, hxU⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen (Proj 𝒜) (Proj.basicOpen 𝒜 s)
    (Proj.isAffineOpen_basicOpen 𝒜 s aux_sym_4595 (Nat.succ_pos j))
  let aux_sym_1384 := Proj.basicOpenIsoAway 𝒜 s aux_sym_4595 (Nat.succ_pos j)
  let ψ := polySubmoduleLocalizationDef_2 𝒜 φ s aux_sym_10045
  let g : Γ(Proj 𝒜, Proj.basicOpen 𝒜 s) →+* K := ψ.comp aux_sym_1384.inv.hom
  have hg : Function.Injective g :=
    (injective_of_poly_submodule_lem 𝒜 φ hφ aux_sym_8921 s aux_sym_10045).comp
      aux_sym_1384.commRingCatIsoToRingEquiv.symm.injective
  have h_step_13064 : ∀ z, g (aux_sym_1384.hom z) = ψ z := fun z => by
    simp [g]
  let Φ : (Proj 𝒜).functionField →+* K := IsFractionRing.lift hg
  have hsurj : Function.Surjective Φ := by
    intro y
    obtain ⟨d, a', ha', s', hs', aux_sym_8036, rfl⟩ := hgen y
    have h_step_18092 : (φ a').coeff d = polyRingHomAlgHomDef_7 φ a' := by
      rw [poly_eq_of_submodule_alg_hom_lem 𝒜 φ aux_sym_8921 ha', Polynomial.coeff_monomial_same]
    have aux_sym_4673 : (φ s').coeff d = polyRingHomAlgHomDef_7 φ s' := by
      rw [poly_eq_of_submodule_alg_hom_lem 𝒜 φ aux_sym_8921 hs', Polynomial.coeff_monomial_same]
    have h_step_33668 : polyRingHomAlgHomDef_7 φ s' ≠ 0 := aux_sym_4673 ▸ aux_sym_8036
    have h_step_35617 : a' * s' ^ j ∈ 𝒜 (d • (j + 1)) := by
      have := SetLike.mul_mem_graded ha' (SetLike.pow_mem_graded j hs')
      convert this using 2
      simp only [smul_eq_mul]
      ring
    have h_step_8116 : s' ^ (j + 1) ∈ 𝒜 (d • (j + 1)) := by
      have := SetLike.pow_mem_graded (j + 1) hs'
      convert this using 2
      simp only [smul_eq_mul]
      ring
    have hden : s ^ d ∈ 𝒜 (d • (j + 1)) := SetLike.pow_mem_graded d aux_sym_4595
    let aux_sym_7014 : HomogeneousLocalization.Away 𝒜 s :=
      HomogeneousLocalization.mk ⟨d • (j + 1), ⟨_, h_step_35617⟩, ⟨_, hden⟩, ⟨d, rfl⟩⟩
    let aux_sym_619 : HomogeneousLocalization.Away 𝒜 s :=
      HomogeneousLocalization.mk ⟨d • (j + 1), ⟨_, h_step_8116⟩, ⟨_, hden⟩, ⟨d, rfl⟩⟩
    refine ⟨algebraMap _ _ (aux_sym_1384.hom aux_sym_7014) / algebraMap _ _ (aux_sym_1384.hom aux_sym_619), ?_⟩
    rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, h_step_13064, h_step_13064]
    simp only [ψ, aux_sym_7014, aux_sym_619, of_poly_submodule_lem_2, map_mul, map_pow]
    rw [h_step_18092, aux_sym_4673]
    have := aux_sym_10045.ne_zero
    field_simp
    ring
  have hcomm : ∀ r : k, Φ (algebraMap k (Proj 𝒜).functionField r) = algebraMap k K r := by
    intro r
    have h1 : algebraMap k (Proj 𝒜).functionField r =
        algebraMap Γ(Proj 𝒜, Proj.basicOpen 𝒜 s) _
          (aux_sym_1384.hom (HomogeneousLocalization.fromZeroRingHom 𝒜 _ (algebraMap k (𝒜 0) r))) := by
      rw [Proj.basicOpenIsoAway_hom, ← scheme_submonoid_lem A 𝒜 s aux_sym_4595 (Nat.succ_pos j)]
      have : Nonempty (⊤ : (Proj 𝒜).Opens) := ⟨⟨x, trivial⟩⟩
      change (Proj 𝒜).germToFunctionField ⊤
          ((Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r)) = _
      have aux_sym_1276 : (Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r) =
            (Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv (algebraMap k (𝒜 0) r) := by
        rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
        rfl
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, aux_sym_1276]
      exact ((Proj 𝒜).presheaf.germ_res_apply _ _ _ _).symm
    rw [h1, IsFractionRing.lift_algebraMap, h_step_13064]
    have hz : HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers s)
        (algebraMap k (𝒜 0) r) =
          HomogeneousLocalization.mk ⟨0, algebraMap k (𝒜 0) r, 1, one_mem _⟩ := rfl
    rw [hz, of_poly_submodule_lem_2]
    simp [polyRingHomAlgHomDef_7]
  exact ⟨AlgEquiv.ofBijective { Φ with commutes' := hcomm } ⟨Φ.injective, hsurj⟩⟩


private noncomputable def polySubalgebraDef_2 {k K : Type} [Field k] [Field K] [Algebra k K]
    (Y : AuxNs400 k K) : Subalgebra k (Polynomial K) :=
  Algebra.adjoin k (Set.range fun i => Polynomial.monomial 1 (Y.x i))

private noncomputable def polyDef_166 {k K : Type} [Field k] [Field K] [Algebra k K]
    (Y : AuxNs400 k K) (d : ℕ) : Submodule k (polySubalgebraDef_2 Y) :=
  Submodule.comap (polySubalgebraDef_2 Y).val.toLinearMap
    (LinearMap.range ((Polynomial.monomial d : K →ₗ[K] Polynomial K).restrictScalars k))

section h_step_1487

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : AuxNs400 k K)

private theorem poly_iff_lem_10 (d : ℕ) (p : polySubalgebraDef_2 Y) :
    p ∈ polyDef_166 Y d ↔ ∃ c : K, Polynomial.monomial d c = (p : Polynomial K) := Iff.rfl

private theorem poly_mem_lem_13 : (Polynomial.X : Polynomial K) ∈ polySubalgebraDef_2 Y := by
  have h : Polynomial.monomial 1 (Y.x 0) ∈ polySubalgebraDef_2 Y := Algebra.subset_adjoin ⟨0, rfl⟩
  rwa [Y.x_zero, Polynomial.monomial_one_one_eq_X] at h

private theorem poly_coeff_mem_lem_4 {p : Polynomial K} (hp : p ∈ polySubalgebraDef_2 Y)
    (d : ℕ) : Polynomial.monomial d (p.coeff d) ∈ polySubalgebraDef_2 Y := by
  induction hp using Algebra.adjoin_induction generalizing d with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [Polynomial.coeff_monomial]
    split_ifs with h
    · subst h
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    · simp
  | algebraMap c =>
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C]
    split_ifs with h
    · subst h
      simpa [Polynomial.algebraMap_apply] using (polySubalgebraDef_2 Y).algebraMap_mem c
    · simp
  | add p q _ _ hp hq =>
    rw [Polynomial.coeff_add, map_add]
    exact add_mem (hp d) (hq d)
  | mul p q _ _ hp hq =>
    rw [Polynomial.coeff_mul, map_sum]
    refine sum_mem fun x hx => ?_
    obtain ⟨i, j⟩ := x
    have hx' : i + j = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    subst hx'
    rw [← Polynomial.monomial_mul_monomial]
    exact mul_mem (hp i) (hq j)

private theorem alg_hom_coeff_mem_of_poly_lem_3 {p : Polynomial K} (hp : p ∈ polySubalgebraDef_2 Y) :
    p.coeff 0 ∈ (algebraMap k K).range := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [Polynomial.coeff_monomial]
    simp
  | algebraMap c =>
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_zero]
    exact ⟨c, rfl⟩
  | add p q _ _ hp hq =>
    rw [Polynomial.coeff_add]
    exact add_mem hp hq
  | mul p q _ _ hp hq =>
    rw [Polynomial.mul_coeff_zero]
    exact mul_mem hp hq

private theorem poly_mem_lem_6 {r : K}
    (hr : r ∈ Algebra.adjoin k (Set.range Y.x)) :
    ∃ D, Polynomial.monomial D r ∈ polySubalgebraDef_2 Y := by
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  | algebraMap c =>
    refine ⟨0, ?_⟩
    have := (polySubalgebraDef_2 Y).algebraMap_mem c
    rwa [Polynomial.algebraMap_apply, ← Polynomial.monomial_zero_left] at this
  | add p q _ _ hp hq =>
    obtain ⟨D₁, h₁⟩ := hp
    obtain ⟨D₂, h₂⟩ := hq
    refine ⟨D₁ + D₂, ?_⟩
    rw [map_add]
    refine add_mem ?_ ?_
    · rw [← Polynomial.monomial_mul_X_pow]
      exact mul_mem h₁ (pow_mem (poly_mem_lem_13 Y) _)
    · rw [add_comm, ← Polynomial.monomial_mul_X_pow]
      exact mul_mem h₂ (pow_mem (poly_mem_lem_13 Y) _)
  | mul p q _ _ hp hq =>
    obtain ⟨D₁, h₁⟩ := hp
    obtain ⟨D₂, h₂⟩ := hq
    exact ⟨D₁ + D₂, by rw [← Polynomial.monomial_mul_monomial]; exact mul_mem h₁ h₂⟩

private instance h_step_51535 : SetLike.GradedMonoid (polyDef_166 Y) where
  one_mem := ⟨1, by simp⟩
  mul_mem := by
    rintro m n p q ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    change _ = (p : Polynomial K) * (q : Polynomial K)
    have ha' : Polynomial.monomial m a = (p : Polynomial K) := ha
    have hb' : Polynomial.monomial n b = (q : Polynomial K) := hb
    simp only [LinearMap.restrictScalars_apply]
    rw [← ha', ← hb', Polynomial.monomial_mul_monomial]

private theorem poly_coeff_eq_zero_lem_3 {n : ℕ} {p : polySubalgebraDef_2 Y}
    (hp : p ∈ polyDef_166 Y n) {i : ℕ} (hi : i ≠ n) : (p : Polynomial K).coeff i = 0 := by
  obtain ⟨c, hc⟩ := hp
  have hc' : Polynomial.monomial n c = (p : Polynomial K) := hc
  rw [← hc', Polynomial.coeff_monomial]
  simp [Ne.symm hi]

private theorem aux_lem_5222 : iSupIndep (polyDef_166 Y) := by
  intro n
  rw [Submodule.disjoint_def]
  intro p hp hp'
  have aux_sym_5181 : (⨆ (j : ℕ) (_ : j ≠ n), polyDef_166 Y j) ≤
      LinearMap.ker ((Polynomial.lcoeff K n).restrictScalars k ∘ₗ (polySubalgebraDef_2 Y).val.toLinearMap) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    intro x hx
    simpa [LinearMap.mem_ker] using poly_coeff_eq_zero_lem_3 Y hx (Ne.symm hj)
  have hpn : (p : Polynomial K).coeff n = 0 := by
    simpa [LinearMap.mem_ker] using aux_sym_5181 hp'
  have hp0 : (p : Polynomial K) = 0 := by
    ext i
    rcases eq_or_ne i n with rfl | hi
    · simpa using hpn
    · simpa using poly_coeff_eq_zero_lem_3 Y hp hi
  exact Subtype.ext (by simpa using hp0)

private theorem i_sup_eq_lem_67 : (⨆ n : ℕ, polyDef_166 Y n) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun p => ?_
  have hsum : p = ∑ i ∈ (p : Polynomial K).support,
      (⟨Polynomial.monomial i ((p : Polynomial K).coeff i),
        poly_coeff_mem_lem_4 Y p.2 i⟩ : polySubalgebraDef_2 Y) :=
    Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact Polynomial.as_sum_support _)
  rw [hsum]
  exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨_, rfl⟩

private theorem aux_lem_25972 : DirectSum.IsInternal (polyDef_166 Y) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (polyDef_166 Y)).2
    ⟨aux_lem_5222 Y, i_sup_eq_lem_67 Y⟩

private noncomputable instance h_step_38608 : GradedAlgebra (polyDef_166 Y) where
  __ := h_step_51535 Y
  decompose' := (Equiv.ofBijective _ (aux_lem_25972 Y)).symm
  left_inv := (Equiv.ofBijective _ (aux_lem_25972 Y)).apply_symm_apply
  right_inv := (Equiv.ofBijective _ (aux_lem_25972 Y)).symm_apply_apply

end h_step_1487

private theorem poly_submodule_ne_zero_lem (k K : Type) [Field k] [Field K] [Algebra k K]
    (Y : AuxNs400 k K) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra k A) (𝒜 : ℕ → Submodule k A)
      (_ : GradedAlgebra 𝒜), Algebra.FiniteType (𝒜 0) A ∧
      Function.Bijective (algebraMap k (𝒜 0)) ∧ (∃ t ∈ 𝒜 1, t ≠ 0) ∧
      ∃ φ : A →ₐ[k] Polynomial K, Function.Injective φ ∧
        (∀ d, ∀ a ∈ 𝒜 d, ∃ c : K, φ a = Polynomial.monomial d c) ∧
        ∀ y : K, ∃ d, ∃ a ∈ 𝒜 d, ∃ s ∈ 𝒜 d, (φ s).coeff d ≠ 0 ∧
          y = (φ a).coeff d / (φ s).coeff d := by
  classical
  have hcoe : ∀ c : k, ((algebraMap k (polyDef_166 Y 0) c : polySubalgebraDef_2 Y) : Polynomial K) =
      Polynomial.C (algebraMap k K c) := fun c => rfl
  have hfg : (polySubalgebraDef_2 Y).FG := ⟨Finset.univ.image fun i => Polynomial.monomial 1 (Y.x i), by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl⟩
  have hft : Algebra.FiniteType k (polySubalgebraDef_2 Y) := (Subalgebra.fg_iff_finiteType _).mp hfg
  have h_step_7012 : IsScalarTower k (polyDef_166 Y 0) (polySubalgebraDef_2 Y) :=
    IsScalarTower.of_algebraMap_eq fun c => rfl
  have hX1 : (⟨Polynomial.X, poly_mem_lem_13 Y⟩ : polySubalgebraDef_2 Y) ∈ polyDef_166 Y 1 :=
    ⟨1, by simp [Polynomial.monomial_one_one_eq_X]⟩
  refine ⟨polySubalgebraDef_2 Y, inferInstance, inferInstance, inferInstance, polyDef_166 Y,
    h_step_38608 Y, ?_, ⟨fun a b h => (algebraMap k K).injective (Polynomial.C_injective (by
      rw [← hcoe, ← hcoe, h])), ?_⟩,
    ⟨⟨Polynomial.X, poly_mem_lem_13 Y⟩, hX1, fun h => Polynomial.X_ne_zero (congrArg Subtype.val h)⟩,
    (polySubalgebraDef_2 Y).val, Subtype.val_injective, ?_, ?_⟩
  · exact Algebra.FiniteType.of_restrictScalars_finiteType k (polyDef_166 Y 0) (polySubalgebraDef_2 Y)
  · rintro ⟨p, c, hc⟩
    have hc' : Polynomial.monomial 0 c = (p : Polynomial K) := hc
    have h0 : (p : Polynomial K).coeff 0 ∈ (algebraMap k K).range :=
      alg_hom_coeff_mem_of_poly_lem_3 Y p.2
    obtain ⟨c₀, hc₀⟩ := h0
    refine ⟨c₀, Subtype.ext (Subtype.ext ?_)⟩
    rw [← hc'] at hc₀ ⊢
    simp only [Polynomial.coeff_monomial] at hc₀
    simp only [ite_true] at hc₀
    rw [hcoe, hc₀, Polynomial.monomial_zero_left]
  · rintro d a ⟨c, hc⟩
    exact ⟨c, (hc : Polynomial.monomial d c = (a : Polynomial K)).symm⟩
  · intro y
    have hy : y ∈ IntermediateField.adjoin k (Set.range Y.x) := by
      rw [Y.intermediate_field_fld_3]
      trivial
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hy
    by_cases hs0 : s = 0
    · refine ⟨0, 0, zero_mem _, 1, SetLike.one_mem_graded (polyDef_166 Y), ?_, ?_⟩
      · simp
      · simp [hs0]
    obtain ⟨D₁, h₁⟩ := poly_mem_lem_6 Y hr
    obtain ⟨D₂, h₂⟩ := poly_mem_lem_6 Y hs
    have h₁' : Polynomial.monomial (D₁ + D₂) r ∈ polySubalgebraDef_2 Y := by
      rw [← Polynomial.monomial_mul_X_pow]
      exact mul_mem h₁ (pow_mem (poly_mem_lem_13 Y) _)
    have h₂' : Polynomial.monomial (D₁ + D₂) s ∈ polySubalgebraDef_2 Y := by
      rw [add_comm, ← Polynomial.monomial_mul_X_pow]
      exact mul_mem h₂ (pow_mem (poly_mem_lem_13 Y) _)
    refine ⟨D₁ + D₂, ⟨_, h₁'⟩, ⟨r, rfl⟩, ⟨_, h₂'⟩, ⟨s, rfl⟩, ?_, ?_⟩
    · simpa using hs0
    · simp


theorem scheme_exists_lem_4 (k K : Type) [Field k] [Field K] [Algebra k K]
    (Y : AuxNs400 k K) :
    ∃ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k)) (_ : IsIntegral X), IsProper f ∧
      letI := schemeDef_31 f; Nonempty (X.functionField ≃ₐ[k] K) := by
  obtain ⟨A, _, _, _, 𝒜, _, hft, h0, ⟨t, ht, aux_sym_9449⟩, φ, hφ, aux_sym_8921, hgen⟩ :=
    poly_submodule_ne_zero_lem k K Y
  have := aux_lem_16815 A 𝒜 t ht aux_sym_9449
  let e : k ≃+* 𝒜 0 := RingEquiv.ofBijective (algebraMap k (𝒜 0)) h0
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))) := by
    have : CommRingCat.ofHom (algebraMap k (𝒜 0)) = e.toCommRingCatIso.hom := rfl
    rw [this]
    infer_instance
  exact ⟨Proj 𝒜, Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0))),
    inferInstance, inferInstance, of_poly_submodule_lem_3 k A K 𝒜 φ hφ aux_sym_8921 hgen⟩

end aux_sym_5167.V.aux_sym_956
