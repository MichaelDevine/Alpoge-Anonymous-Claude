import Mathlib
import Reductions.Derivation.DerivationKaehlerMatrix
import Reductions.Derivation.DerivationKaehlerSubmoduleMem3
import Reductions.Derivation.DerivationKaehlerIdealLe
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Submodule.SubmoduleIdealLocalRing
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Derivation.DerivationSubmoduleIdeal

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AuxNs6572

noncomputable def schemeRingHomDef_8 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) : k →+* X.presheaf.stalk x :=
  (X.presheaf.germ ⊤ x (Opens.mem_top x)).hom.comp (schemeRingHomDef_31 k p ⊤)

@[reducible] noncomputable def auxDef_16 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) : Algebra k (X.presheaf.stalk x) :=
  (schemeRingHomDef_8 k p x).toAlgebra

theorem alg_hom_eq_of_scheme_lem_4 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) :
    @algebraMap k (X.presheaf.stalk x) _ _ (auxDef_16 k p x) = schemeRingHomDef_8 k p x :=
  rfl

theorem eq_of_scheme_lem_59 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (x : X) (hx : x ∈ U) :
    (X.presheaf.germ U x hx).hom.comp (schemeRingHomDef_31 k p U) = schemeRingHomDef_8 k p x := by
  have hle : U ≤ (⊤ : X.Opens) := le_top
  have key : X.presheaf.map (homOfLE hle).op ≫ X.presheaf.germ U x hx
      = X.presheaf.germ (⊤ : X.Opens) x (Opens.mem_top x) := by
    simp
  have aux_sym_4918 : (X.presheaf.germ U x hx).hom.comp (X.presheaf.map (homOfLE hle).op).hom
      = (X.presheaf.germ (⊤ : X.Opens) x (Opens.mem_top x)).hom := by
    rw [← CommRingCat.hom_comp, key]
  show (X.presheaf.germ U x hx).hom.comp (schemeRingHomDef_31 k p U)
      = (X.presheaf.germ (⊤ : X.Opens) x (Opens.mem_top x)).hom.comp (schemeRingHomDef_31 k p ⊤)
  rw [← aux_sym_4918, RingHom.comp_assoc, of_scheme_lem_267 k p hle]

theorem eq_of_scheme_lem_80 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (x : X) (hx : x ∈ U) (a : k) :
    (X.presheaf.germ U x hx).hom (schemeRingHomDef_31 k p U a) = schemeRingHomDef_8 k p x a :=
  DFunLike.congr_fun (eq_of_scheme_lem_59 k p U x hx) a

theorem of_scheme_alg_hom_lem_9 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (x : X) (hx : x ∈ U)
    [Algebra k Γ(X, U)] [Algebra k (X.presheaf.stalk x)] [Algebra Γ(X, U) (X.presheaf.stalk x)]
    (hU : algebraMap k Γ(X, U) = schemeRingHomDef_31 k p U)
    (h_step_10145 : algebraMap k (X.presheaf.stalk x) = schemeRingHomDef_8 k p x)
    (h_step_41252 : algebraMap Γ(X, U) (X.presheaf.stalk x) = (X.presheaf.germ U x hx).hom) :
    IsScalarTower k Γ(X, U) (X.presheaf.stalk x) := by
  refine IsScalarTower.of_algebraMap_eq' ?_
  rw [h_step_10145, h_step_41252, hU, eq_of_scheme_lem_59]

theorem of_scheme_sheaf_lem_22 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (x : X) :
    sheafIdealDef (schemeSheafDef_53 k p I) x =
      @idealDef_67 k _ _ _ (auxDef_16 k p x) (sheafIdealDef I x) := by
  rcases isEmpty_or_nonempty {U : X.affineOpens // x ∈ U.1.1} with hE | ⟨⟨U, hx⟩⟩
  · have h1 : ∀ J : X.IdealSheafData, sheafIdealDef J x = ⊥ := fun J =>
      iSup_of_empty (fun U : {U : X.affineOpens // x ∈ U.1.1} =>
        Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (J.ideal U.1))
    rw [h1 (schemeSheafDef_53 k p I), h1 I]
    exact (@ideal_eq_lem_70 k _ _ _ (auxDef_16 k p x)).symm
  · have hU : IsAffineOpen U.1 := U.2
    let aux_sym_8739 : Algebra k Γ(X, U.1) := schemeDef_172 k p U.1
    let h_step_16098 : Algebra k (X.presheaf.stalk x) := auxDef_16 k p x
    let aux_sym_4859 : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
      (X.presheaf.germ U.1 x hx).hom.toAlgebra
    have : IsScalarTower k Γ(X, U.1) (X.presheaf.stalk x) :=
      of_scheme_alg_hom_lem_9 k p U.1 x hx rfl rfl rfl
    have : Module.FinitePresentation Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) :=
      kaehler_of_scheme_alg_hom_lem k p U rfl
    have h_step_417 : IsLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
        (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hx⟩
    rw [ideal_eq_of_sheaf_lem_2 (schemeSheafDef_53 k p I) x U hx,
      ideal_eq_of_sheaf_lem_2 I x U hx, eq_of_scheme_sheaf_lem_120]
    exact ideal_eq_lem_30 (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (I.ideal U)

theorem of_scheme_sheaf_lem_285 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ)
    (I : X.IdealSheafData) (x : X) :
    sheafIdealDef (schemeSheafDef_58 k p r I) x =
      @idealDef_43 k _ _ _ (auxDef_16 k p x) r (sheafIdealDef I x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      have h := of_scheme_sheaf_lem_22 k p (schemeSheafDef_58 k p r I) x
      rw [eq_of_scheme_sheaf_lem_148, h, ih, eq_of_ideal_lem_29]

theorem le_of_scheme_sheaf_lem_58 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (x : X) (n : ℕ) (h : ((n + 1 : ℕ) : ℕ∞) ≤ aux_sym_9990 I x) :
    (n : ℕ∞) ≤ aux_sym_9990 (schemeSheafDef_53 k p I) x := by
  rw [local_ring_iff_of_sheaf_lem_2] at h ⊢
  rw [of_scheme_sheaf_lem_22 k p I x]
  have key := @le_of_ideal_lem_78 k _ _ _ (auxDef_16 k p x)
    (sheafIdealDef I x) (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (n + 1) h
  rwa [Nat.add_sub_cancel] at key

theorem le_of_scheme_sheaf_lem_92 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (x : X) (n r : ℕ) (h : ((n + r : ℕ) : ℕ∞) ≤ aux_sym_9990 I x) :
    (n : ℕ∞) ≤ aux_sym_9990 (schemeSheafDef_58 k p r I) x := by
  rw [local_ring_iff_of_sheaf_lem_2] at h ⊢
  rw [of_scheme_sheaf_lem_285 k p r I x]
  have key := @le_of_ideal_lem_29 k _ _ _ (auxDef_16 k p x)
    (sheafIdealDef I x) (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (n + r) r h
  rwa [Nat.add_sub_cancel] at key

theorem subset_of_scheme_sheaf_lem_4 (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (r m : ℕ) :
    aux_sym_2398 I m ⊆ aux_sym_2398 (schemeSheafDef_58 k p r I) (m - r) := by
  rcases Nat.lt_or_ge m r with h | h
  · rw [show m - r = 0 from Nat.sub_eq_zero_of_le (le_of_lt h), eq_of_sheaf_lem_53]
    exact Set.subset_univ _
  · intro x hx
    rw [iff_of_sheaf_lem_16] at hx ⊢
    refine le_of_scheme_sheaf_lem_92 k p I x (m - r) r ?_
    rw [Nat.sub_add_cancel h]
    exact hx

private theorem of_ring_hom_alg_hom_lem_38 (k : Type u) [CommRing k] (R : Type u)
    [CommRing R] [Algebra k R] (e : k ≃+* R) (he : ∀ x : k, e x = algebraMap k R x) :
    Algebra.FormallySmooth k R := by
  have : Algebra.FormallySmooth k k := inferInstance
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofRingEquiv (f := e) (fun x => he x))

theorem of_scheme_alg_hom_lem_4 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (U : X.Opens)
    (hU : IsAffineOpen U) [Algebra k Γ(X, U)]
    (h : algebraMap k Γ(X, U) = schemeRingHomDef_31 k p U) :
    Algebra.FormallySmooth k Γ(X, U) := by
  have hQ : RingHom.Smooth (p.appLE ⊤ U (le_of_scheme_lem_19 k p U)).hom :=
    (AlgebraicGeometry.smooth_iff p).mp ‹AlgebraicGeometry.Smooth p›
      (isAffineOpen_top (Spec (CommRingCat.of k))) hU (le_of_scheme_lem_19 k p U)
  let h_step_9349 : Algebra Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) :=
    (p.appLE ⊤ U (le_of_scheme_lem_19 k p U)).hom.toAlgebra
  have hS : Algebra.Smooth Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) := hQ
  have : Algebra.FormallySmooth Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) := hS.formallySmooth
  let h_step_27 : Algebra k Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.toAlgebra
  have : Algebra.FormallySmooth k Γ(Spec (CommRingCat.of k), ⊤) :=
    of_ring_hom_alg_hom_lem_38 k Γ(Spec (CommRingCat.of k), ⊤)
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv (fun _ => rfl)
  have : IsScalarTower k Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) :=
    IsScalarTower.of_algebraMap_eq' (h.trans rfl)
  exact Algebra.FormallySmooth.comp k Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U)

private theorem of_scheme_lem_233 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (U : X.Opens)
    (hU : IsAffineOpen U) : IsNoetherianRing Γ(X, U) := by
  have : IsNoetherianRing k := inferInstance
  have hQ : RingHom.Smooth (p.appLE ⊤ U (le_of_scheme_lem_19 k p U)).hom :=
    (AlgebraicGeometry.smooth_iff p).mp ‹AlgebraicGeometry.Smooth p›
      (isAffineOpen_top (Spec (CommRingCat.of k))) hU (le_of_scheme_lem_19 k p U)
  let h_step_9349 : Algebra Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) :=
    (p.appLE ⊤ U (le_of_scheme_lem_19 k p U)).hom.toAlgebra
  have hS : Algebra.Smooth Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) := hQ
  have e : k ≃+* Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
  have : IsNoetherianRing Γ(Spec (CommRingCat.of k), ⊤) :=
    isNoetherianRing_of_surjective k (↥Γ(Spec (CommRingCat.of k), ⊤)) e.toRingHom e.surjective
  obtain ⟨n, f, hf, -⟩ := hS.finitePresentation
  exact isNoetherianRing_of_surjective
    (MvPolynomial (Fin n) (↥Γ(Spec (CommRingCat.of k), ⊤))) (↥Γ(X, U)) f.toRingHom hf

theorem of_scheme_lem_137 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    IsNoetherianRing (X.presheaf.stalk x) := by
  have : IsLocallyNoetherian X := ⟨fun U => of_scheme_lem_233 k p U.1 U.2⟩
  infer_instance

private theorem mem_of_scheme_lem_32 (X : Scheme.{u}) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U :=
  ⟨(X.affineCover.f (X.affineCover.idx x)).opensRange, X.affineCover.covers x,
    isAffineOpen_opensRange _⟩

theorem of_scheme_lem_486 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    @Algebra.FormallySmooth k _ _ _ (auxDef_16 k p x) := by
  obtain ⟨U, hxU, hU⟩ := mem_of_scheme_lem_32 X x
  let aux_sym_1971 : Algebra k Γ(X, U) := schemeDef_172 k p U
  let h_step_42620 : Algebra k (X.presheaf.stalk x) := auxDef_16 k p x
  let h_step_27532 : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have h_step_42718 : IsScalarTower k Γ(X, U) (X.presheaf.stalk x) :=
    of_scheme_alg_hom_lem_9 k p U x hxU rfl rfl rfl
  have h_step_11938 : Algebra.FormallySmooth k Γ(X, U) := of_scheme_alg_hom_lem_4 k p U hU rfl
  have h_step_45414 : IsLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hxU⟩
  have h_step_21701 : Algebra.FormallySmooth Γ(X, U) (X.presheaf.stalk x) :=
    Algebra.FormallySmooth.of_isLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
  exact Algebra.FormallySmooth.comp k Γ(X, U) (X.presheaf.stalk x)

private theorem kaehler_of_localization_submonoid_lem (k A B : Type u) [CommRing k]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (M : Submonoid A) [IsLocalization M B]
    (hfin : Module.Finite A (KaehlerDifferential k A)) :
    Module.Finite B (KaehlerDifferential k B) := by
  have := hfin
  have : IsLocalizedModule M (KaehlerDifferential.map k k A B) := inferInstance
  have hbc : IsBaseChange B (KaehlerDifferential.map k k A B) :=
    IsLocalizedModule.isBaseChange M B (KaehlerDifferential.map k k A B)
  have : Module.Finite B (TensorProduct A B (KaehlerDifferential k A)) := inferInstance
  exact Module.Finite.equiv hbc.equiv

theorem of_scheme_lem_236 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    letI := auxDef_16 k p x
    Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) := by
  let h_step_42620 : Algebra k (X.presheaf.stalk x) := auxDef_16 k p x
  show Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x))
  obtain ⟨U, hxU, h_step_32797⟩ := mem_of_scheme_lem_32 X x
  let h_step_9349 : Algebra k Γ(X, U) := schemeDef_172 k p U
  let h_step_27532 : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have : IsScalarTower k Γ(X, U) (X.presheaf.stalk x) :=
    of_scheme_alg_hom_lem_9 k p U x hxU rfl rfl rfl
  have : IsLocalization (h_step_32797.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := h_step_32797.isLocalization_stalk ⟨x, hxU⟩
  have : Module.FinitePresentation Γ(X, U) (KaehlerDifferential k Γ(X, U)) :=
    kaehler_of_scheme_alg_hom_lem k p ⟨U, h_step_32797⟩ rfl
  exact kaehler_of_localization_submonoid_lem k Γ(X, U) (X.presheaf.stalk x)
    (h_step_32797.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl inferInstance

private theorem kaehler_of_local_ring_lem (k : Type u) [Field k] (A : Type u)
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra k A] [Algebra.FormallySmooth k A]
    [Module.Finite A (KaehlerDifferential k A)] :
    Module.Free A (KaehlerDifferential k A) := by
  have _h1 : Module.FinitePresentation A (KaehlerDifferential k A) :=
    Module.finitePresentation_of_finite ..
  have _h2 : Module.Projective A (KaehlerDifferential k A) := inferInstance
  have h_step_14148 : Module.Flat A (KaehlerDifferential k A) := inferInstance
  exact Module.free_of_flat_of_isLocalRing

theorem of_scheme_lem_176 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    letI := auxDef_16 k p x
    Module.Free (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) := by
  let h_step_16098 : Algebra k (X.presheaf.stalk x) := auxDef_16 k p x
  have h_step_48821 : IsNoetherianRing (X.presheaf.stalk x) := of_scheme_lem_137 k p x
  have h_step_4191 : Algebra.FormallySmooth k (X.presheaf.stalk x) := of_scheme_lem_486 k p x
  have h_step_32289 : Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) :=
    of_scheme_lem_236 k p x
  exact kaehler_of_local_ring_lem k (X.presheaf.stalk x)

theorem of_scheme_lem_268 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) {n : ℕ} (hn : 1 ≤ n) :
    IsUnit ((n : ℕ) : X.presheaf.stalk x) := by
  have aux_sym_8036 : ((n : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk : IsUnit ((n : ℕ) : k) := IsUnit.mk0 _ aux_sym_8036
  have h := hk.map (schemeRingHomDef_8 k p x)
  rwa [map_natCast] at h

private theorem of_alg_hom_lem_58 (k : Type u) [Field k] [CharZero k] (L : Type u)
    [Field L] [Algebra k L] (A₀ : Type u) [CommRing A₀] [IsDomain A₀] [Algebra k A₀] [Algebra A₀ L]
    [IsScalarTower k A₀ L] [Algebra.FormallySmooth k A₀] [Algebra.IsAlgebraic A₀ L]
    (hinj : Function.Injective (algebraMap A₀ L)) :
    Algebra.FormallySmooth k L := by
  have hunit : ∀ y : nonZeroDivisors A₀, IsUnit (algebraMap A₀ L y) := by
    intro y
    refine isUnit_iff_ne_zero.mpr (fun hy => ?_)
    have h0 : (y : A₀) = 0 := hinj (by rw [hy, map_zero])
    exact nonZeroDivisors.coe_ne_zero y h0
  let h_step_7533 : Algebra (FractionRing A₀) L := (IsLocalization.lift hunit).toAlgebra
  have h_step_22235 : IsScalarTower k A₀ (FractionRing A₀) := inferInstance
  have h_step_48570 : IsScalarTower A₀ (FractionRing A₀) L :=
    IsScalarTower.of_algebraMap_eq (fun a => (IsLocalization.lift_eq hunit a).symm)
  have h_step_26186 : IsScalarTower k (FractionRing A₀) L := by
    refine IsScalarTower.of_algebraMap_eq (fun c => ?_)
    rw [IsScalarTower.algebraMap_apply k A₀ (FractionRing A₀) c,
      ← IsScalarTower.algebraMap_apply A₀ (FractionRing A₀) L,
      ← IsScalarTower.algebraMap_apply k A₀ L]
  have h_step_9800 : Algebra.FormallySmooth A₀ (FractionRing A₀) :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors A₀)
  have h_step_30356 : Algebra.FormallySmooth k (FractionRing A₀) :=
    Algebra.FormallySmooth.comp k A₀ (FractionRing A₀)
  have h_step_14286 : CharZero (FractionRing A₀) :=
    charZero_of_injective_algebraMap (RingHom.injective (algebraMap k (FractionRing A₀)))
  have h_step_50833 : Algebra.IsAlgebraic (FractionRing A₀) L := by
    refine ⟨fun a => ?_⟩
    obtain ⟨q, aux_sym_2439, hqa⟩ := (Algebra.IsAlgebraic.isAlgebraic a : IsAlgebraic A₀ a)
    refine ⟨q.map (algebraMap A₀ (FractionRing A₀)), ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff
        (IsFractionRing.injective A₀ (FractionRing A₀))).mpr aux_sym_2439
    · rw [Polynomial.aeval_map_algebraMap]
      exact hqa
  have h_step_35089 : Algebra.IsSeparable (FractionRing A₀) L := by
    refine ⟨fun a => ?_⟩
    exact (minpoly.irreducible
      ((Algebra.IsAlgebraic.isAlgebraic a : IsAlgebraic (FractionRing A₀) a).isIntegral)).separable
  have h_step_30147 : Algebra.FormallyEtale (FractionRing A₀) L :=
    Algebra.FormallyEtale.of_isSeparable ..
  have h_step_12465 : Algebra.FormallySmooth (FractionRing A₀) L := inferInstance
  exact Algebra.FormallySmooth.comp k (FractionRing A₀) L

private theorem aux_lem_27516 (k : Type u) [Field k] [CharZero k]
    (L : Type u) [Field L] [Algebra k L] {ι : Type u} {x : ι → L}
    (hx : IsTranscendenceBasis k x) : Algebra.FormallySmooth k L := by
  have hai : AlgebraicIndependent k x := hx.1
  have h_step_23085 : Algebra.FormallySmooth k ↥(Algebra.adjoin k (Set.range x)) :=
    Algebra.FormallySmooth.of_equiv hai.aevalEquiv
  have h_step_36380 : Algebra.IsAlgebraic ↥(Algebra.adjoin k (Set.range x)) L := hx.isAlgebraic
  have h_step_20645 : IsDomain ↥(Algebra.adjoin k (Set.range x)) := inferInstance
  exact of_alg_hom_lem_58 k L ↥(Algebra.adjoin k (Set.range x))
    (fun a b h => Subtype.ext h)

private theorem aux_lem_9210 (k : Type u) [Field k] [CharZero k] (L : Type u) [Field L]
    [Algebra k L] : Algebra.FormallySmooth k L := by
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis k L
  exact aux_lem_27516 k L hB

theorem local_ring_of_scheme_alg_hom_lem (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X)
    [Algebra k (IsLocalRing.ResidueField (X.presheaf.stalk x))]
    (_h : algebraMap k (IsLocalRing.ResidueField (X.presheaf.stalk x)) =
      (IsLocalRing.residue (X.presheaf.stalk x)).comp (schemeRingHomDef_8 k p x)) :
    Algebra.FormallySmooth k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
  aux_lem_9210 k (IsLocalRing.ResidueField (X.presheaf.stalk x))

theorem eq_of_scheme_sheaf_lem_290 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    (x : X) {r : ℕ} (hr : aux_sym_9990 I x = (r : ℕ∞)) {j : ℕ} (hj : j ≤ r) :
    aux_sym_9990 (schemeSheafDef_58 k p j I) x = ((r - j : ℕ) : ℕ∞) := by
  let h_step_16098 : Algebra k (X.presheaf.stalk x) := auxDef_16 k p x
  have h_step_48821 : IsNoetherianRing (X.presheaf.stalk x) := of_scheme_lem_137 k p x
  have h_step_4191 : Algebra.FormallySmooth k (X.presheaf.stalk x) := of_scheme_lem_486 k p x
  have h_step_32289 : Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) :=
    of_scheme_lem_236 k p x
  have h_step_25348 : Module.Free (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) :=
    of_scheme_lem_176 k p x
  let h_step_51412 : Algebra k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    ((IsLocalRing.residue (X.presheaf.stalk x)).comp (schemeRingHomDef_8 k p x)).toAlgebra
  have h_step_42718 : IsScalarTower k (X.presheaf.stalk x)
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have h_step_16939 : Algebra.FormallySmooth k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    local_ring_of_scheme_alg_hom_lem k p x rfl
  obtain ⟨h, y, δ, h_step_26873, hδ⟩ := derivation_ideal_eq_lem_2 k (X.presheaf.stalk x)
  have hI' : aux_sym_8641 (sheafIdealDef I x) = (r : ℕ∞) := by
    rw [← eq_of_sheaf_lem_11]; exact hr
  rw [eq_of_sheaf_lem_11, of_scheme_sheaf_lem_285 k p j I x]
  exact eq_of_derivation_ideal_lem_9 k y δ hδ h_step_26873
    (fun n hn => of_scheme_lem_268 k p x hn) hI' hj

private theorem aux_sym_2209 (a : ℕ∞) : a = ⊤ ∨ ∃ n : ℕ, a = (n : ℕ∞) := by
  rcases eq_or_ne a ⊤ with h | h
  · exact Or.inl h
  · exact Or.inr ⟨a.toNat, (ENat.natCast_toNat h).symm⟩

theorem eq_of_scheme_sheaf_lem_209 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    {r m : ℕ} (h : r < m) :
    aux_sym_2398 (schemeSheafDef_58 k p r I) (m - r) = aux_sym_2398 I m := by
  refine Set.Subset.antisymm ?_ (subset_of_scheme_sheaf_lem_4 k p I r m)
  intro x hx
  rw [iff_of_sheaf_lem_16] at hx ⊢
  rcases aux_sym_2209 (aux_sym_9990 I x) with htop | ⟨n, hn⟩
  · rw [htop]
    exact le_top
  · rcases Nat.lt_or_ge n r with hnr | hrn
    · exfalso
      have aux_sym_6647 : aux_sym_9990 (schemeSheafDef_58 k p n I) x = ((n - n : ℕ) : ℕ∞) :=
        eq_of_scheme_sheaf_lem_290 k p I x hn le_rfl
      simp only [Nat.sub_self, Nat.cast_zero] at aux_sym_6647
      have hsplit : r - n + n = r := by omega
      have aux_sym_1264 : schemeSheafDef_58 k p (r - n + n) I =
          schemeSheafDef_58 k p (r - n) (schemeSheafDef_58 k p n I) :=
        of_scheme_sheaf_lem_193 k p (r - n) n I
      rw [hsplit] at aux_sym_1264
      have hle : schemeSheafDef_58 k p n I ≤ schemeSheafDef_58 k p r I := by
        rw [aux_sym_1264]
        exact le_of_scheme_sheaf_lem_46 k p (r - n) (schemeSheafDef_58 k p n I)
      have h1 : aux_sym_9990 (schemeSheafDef_58 k p r I) x ≤ 0 := by
        have h2 := le_of_sheaf_lem_17 hle x
        rwa [aux_sym_6647] at h2
      have h3 : ((m - r : ℕ) : ℕ∞) ≤ 0 := le_trans hx h1
      have h4 : m - r ≤ 0 := by exact_mod_cast h3
      omega
    · have key : aux_sym_9990 (schemeSheafDef_58 k p r I) x = ((n - r : ℕ) : ℕ∞) :=
        eq_of_scheme_sheaf_lem_290 k p I x hn hrn
      rw [key] at hx
      have hmn : m - r ≤ n - r := by exact_mod_cast hx
      have hmn' : m ≤ n := by omega
      rw [hn]
      exact_mod_cast hmn'

theorem eq_of_scheme_sheaf_lem_42 (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m) :
    ((schemeSheafDef_58 k p (m - 1) I).support : Set X) = aux_sym_2398 I m := by
  have h1 : m - 1 < m := by omega
  have h2 : m - (m - 1) = 1 := by omega
  have h3 := eq_of_scheme_sheaf_lem_209 k p I (r := m - 1) (m := m) h1
  rw [h2] at h3
  rw [← h3]
  ext x
  exact (iff_of_sheaf_lem_5 (schemeSheafDef_58 k p (m - 1) I) x).symm

theorem of_scheme_sheaf_lem_9 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    (m : ℕ) : IsClosed (aux_sym_2398 I m) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [eq_of_sheaf_lem_53]
    exact isClosed_univ
  · have hm1 : 1 ≤ m := by omega
    rw [← eq_of_scheme_sheaf_lem_42           k p I hm1]
    exact (schemeSheafDef_58          k p (m - 1) I).support.2

private theorem eq_of_scheme_sheaf_lem_252 {X : Scheme.{u}} (J : X.IdealSheafData)
    (aux_sym_5952 : (J.support : Set X) = (∅ : Set X)) (U : X.affineOpens) :
    J.ideal U = ⊤ := by
  have hcover : (⨆ f : (J.ideal U : Set Γ(X, U.1)), X.basicOpen (f : Γ(X, U.1))) = U.1 := by
    refine le_antisymm (iSup_le fun f => X.basicOpen_le (f : Γ(X, U.1))) ?_
    rw [SetLike.le_def]
    intro x hxU
    have hxs : x ∉ J.support := by
      intro hc
      have hmem : x ∈ (J.support : Set X) := hc
      rw [aux_sym_5952] at hmem
      simp at hmem
    have hnle : ¬ sheafIdealDef J x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := fun hc =>
      hxs ((local_ring_iff_of_sheaf_lem J x).mpr hc)
    rw [ideal_eq_of_sheaf_lem_2 J x U hxU, Ideal.map_le_iff_le_comap,
      SetLike.not_le_iff_exists] at hnle
    obtain ⟨a, ha, aux_sym_2090⟩ := hnle
    have hbo : x ∈ X.basicOpen a := by
      refine (X.mem_basicOpen a x hxU).mpr ?_
      by_contra hc
      exact aux_sym_2090 (Ideal.mem_comap.mpr ((IsLocalRing.mem_maximalIdeal _).mpr
        (mem_nonunits_iff.mpr hc)))
    exact Opens.mem_iSup.mpr ⟨⟨a, ha⟩, hbo⟩
  have h_step_26873 := (IsAffineOpen.iSup_basicOpen_eq_self_iff U.2).mp hcover
  rwa [Ideal.span_eq] at h_step_26873

theorem eq_of_scheme_sheaf_lem_168 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    (m : ℕ) (h : aux_sym_2398 I (m + 1) = (∅ : Set X)) :
    schemeSheafDef_58 k p m I = ⊤ := by
  have hsupp : ((schemeSheafDef_58 k p m I).support : Set X) = (∅ : Set X) := by
    have h2 := eq_of_scheme_sheaf_lem_42 k p I (m := m + 1) (Nat.le_add_left 1 m)
    simp only [Nat.add_sub_cancel] at h2
    exact h2.trans h
  refine le_antisymm le_top ?_
  intro U
  rw [eq_of_scheme_sheaf_lem_252 (schemeSheafDef_58 k p m I) hsupp U]
  exact le_top

end AuxNs6572
