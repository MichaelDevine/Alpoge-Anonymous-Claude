module
public import Proofs.MvPolynomial.MvpolyPolyRingHom8
public import Proofs.MvPolynomial.MvpolyMatrixIdeal8
public import Proofs.Derivation.DerivationMvpolyMatrixMem4
public import Proofs.Localization.LocalizationAlgHomSubalgebra2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

abbrev aux_sym_7118 (M : ℕ) (f : Frame g M) : aux_sym_7552 g M :=
  ⟨auxDef_10476 M f, aux_mem_lem_1733 M f⟩

abbrev aux_sym_4291 (M : ℕ) (a : aux_sym_10374 g M) : aux_sym_7552 g M :=
  ⟨aux_sym_3115 M a, aux_sym_4061 M a⟩

private def aux_sym_137 (g M : ℕ) : aux_sym_7552 g M →ₐ[ℚ] aux_sym_10545 g :=
  (IsScalarTower.toAlgHom ℚ (aux_sym_765 g) (aux_sym_10545 g)).comp (aux_sym_7552 g M).val

private theorem alg_hom_eq_lem_409 (r : aux_sym_7552 g M) :
    aux_sym_137 g M r = algebraMap (aux_sym_765 g) (aux_sym_10545 g) r.1 := rfl

private theorem aux_injective_lem_95 (g M : ℕ) : Function.Injective (aux_sym_137 g M) :=
  (IsFractionRing.injective (aux_sym_765 g) (aux_sym_10545 g)).comp Subtype.val_injective

private theorem aux_mem_lem_1450 (r : aux_sym_7552 g M) : aux_sym_137 g M r ∈ subalgebraDef_12 g M :=
  ⟨r.1, r.2, rfl⟩

private theorem of_ring_hom_lem_218 {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} (hf : f.Etale) (e : S ≃+* T) : (e.toRingHom.comp f).Etale := by
  algebraize [f, e.toRingHom.comp f]
  exact Algebra.Etale.of_equiv (AlgEquiv.ofRingEquiv (f := e) fun _ ↦ rfl)

private theorem aux_eq_lem_14554 (hfin : submoduleFinsetDef_6 g M) :
    ∃ s : Set (aux_sym_7552 g M), s.Finite ∧ Algebra.adjoin ℚ s = ⊤ := by
  obtain ⟨s, hs⟩ := hfin
  refine ⟨Subtype.val ⁻¹' (s : Set (aux_sym_765 g)) ∪ Set.range (aux_sym_4291 M), ?_, ?_⟩
  · exact (s.finite_toSet.preimage Subtype.val_injective.injOn).union (Set.finite_range _)
  refine eq_top_iff.mpr fun r _ ↦ ?_
  have hr : r.1 ∈ (Algebra.adjoin ℚ (Subtype.val ⁻¹' (s : Set (aux_sym_765 g)) ∪
      Set.range (aux_sym_4291 M))).map (aux_sym_7552 g M).val := by
    rw [← Algebra.adjoin_image]
    have hmem : r.1 ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (aux_sym_3115 (g := g) M)))
        (s : Set (aux_sym_765 g)) := by
      have h := r.2
      rw [← SetLike.mem_coe, hs] at h
      exact h
    suffices h : ∀ z ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (aux_sym_3115 (g := g) M)))
        (s : Set (aux_sym_765 g)), z ∈ Algebra.adjoin ℚ (Subtype.val '' (Subtype.val ⁻¹' (s : Set (aux_sym_765 g)) ∪
          Set.range (aux_sym_4291 M))) from h _ hmem
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      have hyR : y ∈ aux_sym_7552 g M := by
        rw [← SetLike.mem_coe, hs]
        exact Submodule.subset_span hy
      exact Algebra.subset_adjoin ⟨⟨y, hyR⟩, Or.inl hy, rfl⟩
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | smul a y _ hy =>
      rw [Algebra.smul_def]
      refine mul_mem (Algebra.adjoin_mono ?_ a.2) hy
      rintro _ ⟨c, rfl⟩
      exact ⟨aux_sym_4291 M c, Or.inr ⟨c, rfl⟩, rfl⟩
  obtain ⟨r', hr', he⟩ := hr
  obtain rfl : r' = r := Subtype.ext he
  exact hr'

private theorem aux_eq_zero_lem_796 : aux_sym_137 g M 0 = 0 := map_zero (aux_sym_137 g M)

private theorem aux_eq_lem_3375 (a b : aux_sym_7552 g M) : aux_sym_137 g M (a + b) = aux_sym_137 g M a + aux_sym_137 g M b :=
  map_add (aux_sym_137 g M) a b

private theorem aux_lem_13661 (a b : aux_sym_7552 g M) : aux_sym_137 g M (a * b) = aux_sym_137 g M a * aux_sym_137 g M b :=
  map_mul (aux_sym_137 g M) a b

private theorem aux_eq_lem_16222 (a : aux_sym_7552 g M) (k : ℕ) : aux_sym_137 g M (a ^ k) = aux_sym_137 g M a ^ k :=
  map_pow (aux_sym_137 g M) a k

private theorem of_ring_hom_lem_7 {P S : Type*} [CommRing P] [CommRing S] [Subsingleton S] (φ : P →+* S) :
    φ.Etale := by
  let : Algebra P S := φ.toAlgebra
  have : IsLocalization.Away (0 : P) S :=
    IsLocalization.Away.mk 0 (isUnit_of_subsingleton _) (fun _ ↦ ⟨0, 0, Subsingleton.elim _ _⟩)
      (fun _ _ _ ↦ ⟨1, by simp⟩)
  exact Algebra.Etale.of_isLocalizationAway (0 : P)

private theorem mvpoly_localization_lem_11 {R ι : Type*} [CommRing R] [Algebra ℚ R] {u t : R} (hu : IsUnit u)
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
  exact of_ring_hom_lem_218 h e.toRingEquiv

private theorem aux_mem_lem_1305 {s : Set (aux_sym_7552 g M)} (h_step_14794 : Algebra.adjoin ℚ s = ⊤)
    (t' : aux_sym_10545 g) (c : aux_sym_7552 g M) :
    aux_sym_137 g M c ∈ Algebra.adjoin ℚ (insert t' (aux_sym_137 g M '' s)) := by
  refine Algebra.adjoin_mono (Set.subset_insert _ _) ?_
  rw [Algebra.adjoin_image, h_step_14794]
  exact ⟨c, Algebra.mem_top, rfl⟩

private theorem matrix_det_lem_5 (f : Frame g M) :
    (Matrix.of fun a j ↦ aux_sym_2545 (g := g) a (aux_sym_137 g M (aux_sym_4291 M (f j)))).det =
      aux_sym_137 g M (aux_sym_7118 M f) :=
  matrix_det_lem_38 fun j ↦ aux_sym_3115 M (f j)

private theorem aux_sym_5262 {s : Set (aux_sym_7552 g M)} (h_step_14794 : Algebra.adjoin ℚ s = ⊤)
    (t' : aux_sym_10545 g) (f : Frame g M) (y : aux_sym_7552 g M) (i : optionDef_95 g) :
    ((Matrix.of fun a j ↦ aux_sym_2545 (g := g) a (aux_sym_137 g M (aux_sym_4291 M (f j)))).updateCol i
      fun a ↦ aux_sym_2545 a (aux_sym_137 g M y)).det ∈ Algebra.adjoin ℚ (insert t' (aux_sym_137 g M '' s)) := by
  have h_step_47478 : (Matrix.of fun a j ↦ aux_sym_2545 (g := g) a
      (aux_sym_137 g M (aux_sym_4291 M (f j)))).updateCol i (fun a ↦ aux_sym_2545 a (aux_sym_137 g M y)) =
      Matrix.of fun a j ↦ aux_sym_2545 a (algebraMap (aux_sym_765 g) (aux_sym_10545 g)
        (Function.update (fun s ↦ aux_sym_3115 M (f s)) i y.1 j)) := by
    ext a j
    simp only [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
    split_ifs <;> rfl
  rw [h_step_47478, matrix_det_lem_38]
  exact aux_mem_lem_1305 h_step_14794 t' ⟨_, aux_mem_lem_673 y.2 f i⟩

private theorem mvpoly_localization_ne_zero_lem_3 (hfin : submoduleFinsetDef_6 g M) (aux_sym_6778 : cardDef_86 g M)
    (f : Frame g M) (h0 : auxDef_10476 M f ≠ 0) :
    ∃ a : ℚ, a ≠ 0 ∧ (aeval (fun i ↦ algebraMap (aux_sym_7552 g M)
      (Localization.Away (algebraMap ℚ (aux_sym_7552 g M) a * aux_sym_7118 M f)) (aux_sym_4291 M (f i))) :
        MvPolynomial (optionDef_95 g) ℚ →ₐ[ℚ] _).toRingHom.Etale := by
  have aux_sym_8036 : aux_sym_137 g M (aux_sym_7118 M f) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (aux_sym_765 g) (aux_sym_10545 g))).mpr h0
  obtain ⟨s, hsfin, h_step_14794⟩ := aux_eq_lem_14554 hfin
  exact AuxNs5190.mvpoly_localization_ne_zero_of_derivation_lem (A := ℚ) (K := ℚ) (H := aux_sym_10545 g) (aux_sym_137 g M)
    (aux_injective_lem_95 g M) s hsfin h_step_14794 (aux_sym_7118 M f) (aux_sym_137 g M (aux_sym_7118 M f))⁻¹
    (mul_inv_cancel₀ aux_sym_8036) (fun i ↦ aux_sym_4291 M (f i)) (fun i ↦ aux_sym_2545 i)
    (aux_sym_137 g M (aux_sym_7118 M f))⁻¹ (Algebra.subset_adjoin (Set.mem_insert _ _))
    (by rw [matrix_det_lem_5]; exact inv_mul_cancel₀ aux_sym_8036) (fun y _ i ↦ aux_sym_5262 h_step_14794 _ f y i) aux_sym_6778

theorem mvpoly_localization_lem_2 (hfin : submoduleFinsetDef_6 g M) (aux_sym_6778 : cardDef_86 g M) (f : Frame g M) :
    (aeval (fun i => algebraMap (aux_sym_7552 g M) (Localization.Away (aux_sym_7118 M f)) (aux_sym_4291 M (f i))) :
      MvPolynomial (optionDef_95 g) ℚ →ₐ[ℚ] Localization.Away (aux_sym_7118 M f)).toRingHom.Etale := by
  by_cases h0 : auxDef_10476 M f = 0
  · have ht : aux_sym_7118 M f = 0 := Subtype.ext h0
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (aux_sym_7118 M f))
      (aux_sym_7118 M f)
    have h1 : algebraMap (aux_sym_7552 g M) (Localization.Away (aux_sym_7118 M f)) (aux_sym_7118 M f) = 0 :=
      (congrArg (algebraMap (aux_sym_7552 g M) (Localization.Away (aux_sym_7118 M f))) ht).trans (map_zero _)
    rw [h1, isUnit_zero_iff] at hu
    have := subsingleton_of_zero_eq_one hu
    exact of_ring_hom_lem_7 _
  obtain ⟨a, ha, het⟩ := mvpoly_localization_ne_zero_lem_3 hfin aux_sym_6778 f h0
  exact mvpoly_localization_lem_11 ((IsUnit.mk0 a ha).map _) _ het

private theorem alg_hom_eq_of_localization_lem {R K : Type*} [CommRing R] [IsDomain R] [Field K]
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
  have h_step_53766 : Function.Injective l := by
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
    (g := Algebra.ofId (Localization.Away t) K) h_step_53766
  set x' : FractionRing (Localization.Away t) :=
    algebraMap _ _ (algebraMap R (Localization.Away t) p) / algebraMap _ _ (algebraMap R (Localization.Away t) q)
    with hx'
  have hL : ∀ z : Localization.Away t, L (algebraMap _ (FractionRing (Localization.Away t)) z) = l z :=
    fun z ↦ IsFractionRing.lift_algebraMap h_step_53766 z
  have h_step_18414 : L x' = algebraMap R K p / algebraMap R K q := by
    rw [hx', map_div₀, hL, hL]
    exact congrArg₂ (· / ·) (hl p) (hl q)
  have hxA : IsIntegral (Localization.Away t) (algebraMap R K p / algebraMap R K q) := hx.tower_top
  rw [← h_step_18414] at hxA
  have h_step_37451 : IsIntegral (Localization.Away t) x' := (isIntegral_algHom_iff L L.toRingHom.injective).mp hxA
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (K := FractionRing (Localization.Away t))).mp h_step_37451
  obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) y
  change IsLocalization.mk' _ c s = y at hcs
  subst hcs
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
  refine ⟨k, c, ?_⟩
  have h_step_18595 : l (IsLocalization.mk' (Localization.Away t) c s) = algebraMap R K p / algebraMap R K q := by
    rw [← h_step_18414, ← hy, hL]
  have h := (IsLocalization.lift_mk'_spec hunit c _ s).mp h_step_18595
  rw [← hk, map_pow] at h
  rw [h, mul_comm]

private theorem localization_lem_6 (hfin : submoduleFinsetDef_6 g M) (aux_sym_6778 : cardDef_86 g M)
    (f : Frame g M) (h0 : auxDef_10476 M f ≠ 0) : IsIntegrallyClosed (Localization.Away (aux_sym_7118 M f)) := by
  have aux_sym_9449 : aux_sym_7118 M f ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
  have : IsDomain (Localization.Away (aux_sym_7118 M f)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors aux_sym_9449)
  let : Algebra (MvPolynomial (optionDef_95 g) ℚ) (Localization.Away (aux_sym_7118 M f)) :=
    (aeval (fun i ↦ algebraMap (aux_sym_7552 g M) (Localization.Away (aux_sym_7118 M f))
      (aux_sym_4291 M (f i))) : MvPolynomial (optionDef_95 g) ℚ →ₐ[ℚ] _).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (optionDef_95 g) ℚ) (Localization.Away (aux_sym_7118 M f)) :=
    mvpoly_localization_lem_2 hfin aux_sym_6778 f
  exact aux_sym_5167.AuxStruct51.aux_lem_15255 (P := MvPolynomial (optionDef_95 g) ℚ)

private theorem aux_lem_25788 {x : aux_sym_10545 g} (hx : x ∈ subfieldDef_2 g M) :
    ∃ p q : aux_sym_7552 g M, x = aux_sym_137 g M p / aux_sym_137 g M q := by
  rw [subfieldDef_2, Subfield.mem_closure_iff] at hx
  obtain ⟨p, hp, q, hq, rfl⟩ := hx
  rw [← Subalgebra.coe_toSubring, Subring.closure_eq] at hp hq
  obtain ⟨p', hp', rfl⟩ := hp
  obtain ⟨q', hq', rfl⟩ := hq
  exact ⟨⟨p', hp'⟩, ⟨q', hq'⟩, rfl⟩

private theorem aux_lem_25667 {x : aux_sym_10545 g} (hxi : IsIntegral (subalgebraDef_12 g M) x) :
    IsIntegral (aux_sym_7552 g M) x := by
  let e : aux_sym_7552 g M ≃ₐ[ℚ] subalgebraDef_12 g M := Subalgebra.equivMapOfInjective (aux_sym_7552 g M)
    (IsScalarTower.toAlgHom ℚ (aux_sym_765 g) (aux_sym_10545 g)) (IsFractionRing.injective (aux_sym_765 g) (aux_sym_10545 g))
  have hcomp : (algebraMap (aux_sym_7552 g M) (aux_sym_10545 g)).comp e.symm.toRingHom =
      (RingHom.id (aux_sym_10545 g)).comp (algebraMap (subalgebraDef_12 g M) (aux_sym_10545 g)) := by
    ext s
    exact congrArg Subtype.val (e.apply_symm_apply s)
  exact IsIntegral.map_of_comp_eq _ _ hcomp hxi

private theorem aux_mem_lem_1605 (hfin : submoduleFinsetDef_6 g M) (aux_sym_6778 : cardDef_86 g M)
    (f : Frame g M) {x : aux_sym_10545 g} (hx : x ∈ subfieldDef_2 g M) (hxi : IsIntegral (subalgebraDef_12 g M) x) :
    ∃ k : ℕ, x * aux_sym_137 g M (aux_sym_7118 M f) ^ k ∈ subalgebraDef_12 g M := by
  by_cases h0 : auxDef_10476 M f = 0
  · refine ⟨1, ?_⟩
    have h1 : aux_sym_137 g M (aux_sym_7118 M f) = 0 := by
      rw [alg_hom_eq_lem_409]
      exact (congrArg _ h0).trans (map_zero _)
    rw [h1, pow_one, mul_zero]
    exact zero_mem _
  have aux_sym_9449 : aux_sym_7118 M f ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
  have := localization_lem_6 hfin aux_sym_6778 f h0
  obtain ⟨p, q, rfl⟩ := aux_lem_25788 hx
  obtain ⟨k, c, hc⟩ := alg_hom_eq_of_localization_lem (K := aux_sym_10545 g) (aux_injective_lem_95 g M) aux_sym_9449
    (aux_lem_25667 hxi)
  refine ⟨k, ?_⟩
  have hc' : aux_sym_137 g M c = aux_sym_137 g M p / aux_sym_137 g M q * aux_sym_137 g M (aux_sym_7118 M f) ^ k := hc
  rw [← hc']
  exact aux_mem_lem_1450 c

theorem alg_hom_mem_lem_56 (hfin : submoduleFinsetDef_6 g M) (aux_sym_6778 : cardDef_86 g M)
    (h_step_3470 : matrixIdealComplexDef g M) {n : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ}
    (hn : ∀ σ, n σ ≠ 0 → auxDef_13019 σ) {x : aux_sym_10545 g} (hx : x ∈ subfieldDef_2 g M)
    (hxi : IsIntegral (subalgebraDef_12 g M) x) :
    ∃ m : ℕ, x * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n) ^ m ∈ subalgebraDef_12 g M := by
  classical
  let J : Ideal (aux_sym_7552 g M) :=
    { carrier := {r | x * aux_sym_137 g M r ∈ subalgebraDef_12 g M}
      add_mem' := fun {a b} ha hb ↦ by
        change x * aux_sym_137 g M (a + b) ∈ subalgebraDef_12 g M
        rw [aux_eq_lem_3375, mul_add]
        exact add_mem ha hb
      zero_mem' := by
        change x * aux_sym_137 g M 0 ∈ subalgebraDef_12 g M
        rw [aux_eq_zero_lem_796, mul_zero]
        exact zero_mem _
      smul_mem' := fun c r hr ↦ by
        change x * aux_sym_137 g M (c * r) ∈ subalgebraDef_12 g M
        rw [aux_lem_13661, mul_left_comm]
        exact mul_mem (aux_mem_lem_1450 c) hr }
  have hW : ∀ f, aux_sym_7118 M f ∈ J.radical := fun f ↦ by
    obtain ⟨k, hk⟩ := aux_mem_lem_1605 hfin aux_sym_6778 f hx hxi
    refine ⟨k, ?_⟩
    change x * aux_sym_137 g M (aux_sym_7118 M f ^ k) ∈ subalgebraDef_12 g M
    rwa [aux_eq_lem_16222]
  have h_step_26873 : Ideal.span (Set.range fun f : Frame g M => aux_sym_7118 M f) ≤ J.radical :=
    Ideal.span_le.mpr (by rintro _ ⟨f, rfl⟩; exact hW f)
  have hT : ∀ σ, auxDef_13019 σ → prodDef_72 M σ ∈ J.radical := fun σ hσ ↦ by
    have h := Ideal.radical_mono h_step_26873 (h_step_3470.1 σ hσ).1
    rwa [Ideal.radical_idem] at h
  have hsum : (⟨sumDef_171 M n, aux_mem_lem_865 M n⟩ : aux_sym_7552 g M) =
      ∑ σ, (n σ : aux_sym_7552 g M) * prodDef_72 M σ := by
    apply Subtype.ext
    simp [sumDef_171]
  have hch : (⟨sumDef_171 M n, aux_mem_lem_865 M n⟩ : aux_sym_7552 g M) ∈ J.radical := by
    rw [hsum]
    refine Ideal.sum_mem _ fun σ _ ↦ ?_
    by_cases h : n σ = 0
    · simp [h]
    · exact Ideal.mul_mem_left _ _ (hT σ (hn σ h))
  obtain ⟨m, hm⟩ := hch
  refine ⟨m, ?_⟩
  have h : x * aux_sym_137 g M (⟨sumDef_171 M n, aux_mem_lem_865 M n⟩ ^ m) ∈ subalgebraDef_12 g M := hm
  rwa [aux_eq_lem_16222] at h

end aux_sym_5167.aux_sym_6953
