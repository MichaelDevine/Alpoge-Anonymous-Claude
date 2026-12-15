import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936ChosenSchemesCurves1244
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936Irred
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemeSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLtPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

theorem schemes_curves_eq_of_scheme_lem_862 {V P : Scheme.{u}}
    (h : topologicalKrullDim ↥V = topologicalKrullDim ↥P) :
    schemeSchemeDef_8 V = schemeSchemeDef_8 P := by
  rw [scheme_le_lem_16, scheme_le_lem_16, h]

theorem scheme_eq_lem_6 (X : Scheme.{u}) (U : X.Opens) (x : U.toScheme) :
    ringKrullDim (U.toScheme.presheaf.stalk x) = ringKrullDim (X.presheaf.stalk (U.ι.base x)) := by
  have : IsIso (Scheme.Hom.stalkMap U.ι x) := inferInstance
  exact (ringKrullDim_eq_of_ringEquiv
    (asIso (Scheme.Hom.stalkMap U.ι x)).commRingCatIsoToRingEquiv).symm

private theorem scheme_prop_lem_24 {X : Scheme.{u}} (U : X.Opens)
    (y : U.toScheme) (h : IsNoetherianRing (X.presheaf.stalk (U.ι.base y))) :
    IsNoetherianRing (U.toScheme.presheaf.stalk y) := by
  have : IsIso (Scheme.Hom.stalkMap U.ι y) := inferInstance
  have := h
  exact isNoetherianRing_of_ringEquiv _
    (asIso (Scheme.Hom.stalkMap U.ι y)).commRingCatIsoToRingEquiv

theorem schemes_curves_le_of_scheme_lem_128 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.IsLocallyNoetherian X]
    {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m) (x : X) (hx : x ∈ U) :
    ringKrullDim (X.presheaf.stalk x) ≤ ((m : ℕ∞) : WithBot ℕ∞) := by
  have := c.val_fld_5402
  have : IsNoetherianRing (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme)) :=
    scheme_prop_lem_24 U _ inferInstance
  have h1 : ringKrullDim (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme))
      ≤ ((m : ℕ∞) : WithBot ℕ∞) :=
    schemes_curves_le_of_scheme_lem_64 c.map (⟨x, hx⟩ : U.toScheme)
  rw [scheme_eq_lem_6 X U (⟨x, hx⟩ : U.toScheme)] at h1
  exact h1

theorem schemes_curves_le_of_scheme_lem_66 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.IsLocallyNoetherian X]
    {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m) (hU : IsAffineOpen U)
    (coeff_ne_zero_of_val_lem : (U : Set ↥X).Nonempty) :
    ((m : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim ↥X := by
  obtain ⟨x, hx, polynomial_rings_eq_lem_148⟩ := closed_scheme_mem_lem U hU coeff_ne_zero_of_val_lem
  have : IsAffine U.toScheme := hU
  have := c.val_fld_5402
  have : IsNoetherianRing (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme)) :=
    scheme_prop_lem_24 U _ inferInstance
  have h1 : ringKrullDim (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme))
      = ((m : ℕ∞) : WithBot ℕ∞) :=
    schemes_curves_eq_of_closed_scheme_lem_18 c.map (⟨x, hx⟩ : U.toScheme) polynomial_rings_eq_lem_148
  have h2 := scheme_eq_lem_6 X U (⟨x, hx⟩ : U.toScheme)
  have h3 := schemes_curves_le_of_scheme_lem_52 X (U.ι.base (⟨x, hx⟩ : U.toScheme))
  calc ((m : ℕ∞) : WithBot ℕ∞)
      = ringKrullDim (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme)) := h1.symm
    _ = ringKrullDim (X.presheaf.stalk (U.ι.base (⟨x, hx⟩ : U.toScheme))) := h2
    _ ≤ topologicalKrullDim ↥X := h3

private theorem schemes_curves_prop_lem_1502 (K : Type v) (D : Type w) [Field K]
    [CommRing D] [IsDomain D] [Algebra K D] [Algebra.EssFiniteType K D]
    [Algebra.FormallyUnramified K D] : IsField D := by
  have : Algebra.FormallyUnramified D (FractionRing D) :=
    Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors D)
  have : Algebra.EssFiniteType D (FractionRing D) :=
    Algebra.EssFiniteType.of_isLocalization (FractionRing D) (nonZeroDivisors D)
  have : Algebra.FormallyUnramified K (FractionRing D) :=
    Algebra.FormallyUnramified.comp K D (FractionRing D)
  have : Algebra.EssFiniteType K (FractionRing D) :=
    Algebra.EssFiniteType.comp K D (FractionRing D)
  have : Algebra.IsSeparable K (FractionRing D) :=
    (Algebra.FormallyUnramified.iff_isSeparable K (FractionRing D)).mp inferInstance
  have : Algebra.IsIntegral K D :=
    ⟨fun y => (Algebra.IsSeparable.isIntegral K (algebraMap D (FractionRing D) y)).tower_bot
      (IsFractionRing.injective D (FractionRing D))⟩
  exact isField_of_isIntegral_of_isField' (Field.toIsField K)

private theorem schemes_curves_eq_of_ideal_prime_lem_6 (R : Type v) (D : Type w) [CommRing R]
    [CommRing D] [IsDomain D] [Algebra R D] [Algebra.EssFiniteType R D]
    [Algebra.FormallyUnramified R D]
    (p : Ideal R) (hp : p.IsPrime) (det_exists_lem_30 : ∀ r : R, algebraMap R D r = 0 ↔ r ∈ p)
    (Q : Ideal D) (hQ : Q.IsPrime) (matrix_linear_eq_lem_12664 : ∀ r : R, algebraMap R D r ∈ Q → r ∈ p) :
    Q = ⊥ := by
  have := hp
  have := hQ
  have : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
  obtain ⟨M, h_step_hyp_22732⟩ : ∃ M : Submonoid D, M = Submonoid.map (algebraMap R D) p.primeCompl :=
    ⟨_, rfl⟩
  have h_iff_hyp_92 : ∀ r : R, r ∈ p.primeCompl → algebraMap R D r ∈ M := by
    intro r hr
    rw [h_step_hyp_22732]
    exact Submonoid.mem_map.mpr ⟨r, hr, rfl⟩
  have h_step_hyp_39898 : M ≤ nonZeroDivisors D := by
    intro z hz
    rw [h_step_hyp_22732] at hz
    obtain ⟨r, hr, rfl⟩ := Submonoid.mem_map.mp hz
    refine mem_nonZeroDivisors_of_ne_zero ?_
    intro h0
    exact hr ((det_exists_lem_30 r).mp h0)
  have : IsDomain (Localization M) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization M) h_step_hyp_39898
  have : Algebra.FormallyUnramified D (Localization M) :=
    Algebra.FormallyUnramified.of_isLocalization M
  have : Algebra.EssFiniteType D (Localization M) :=
    Algebra.EssFiniteType.of_isLocalization (Localization M) M
  have : Algebra.FormallyUnramified R (Localization M) :=
    Algebra.FormallyUnramified.comp R D (Localization M)
  have : Algebra.EssFiniteType R (Localization M) :=
    Algebra.EssFiniteType.comp R D (Localization M)
  have witt_subspace_eq_zero_lem_174 : ∀ a : R, a ∈ p → algebraMap R (Localization M) a = 0 := by
    intro a ha
    rw [IsScalarTower.algebraMap_apply R D (Localization M) a, (det_exists_lem_30 a).mpr ha, map_zero]
  have h_ideal_le_hyp_8 : ∀ z : nonZeroDivisors (R ⧸ p),
      IsUnit (Ideal.Quotient.lift p (algebraMap R (Localization M)) witt_subspace_eq_zero_lem_174 (z : R ⧸ p)) := by
    rintro ⟨z, hz⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    have coeff_ne_zero_of_val_lem : (Ideal.Quotient.mk p r) ≠ 0 := nonZeroDivisors.ne_zero hz
    have hrp : r ∈ p.primeCompl := fun hmem => coeff_ne_zero_of_val_lem (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
    have h1 : Ideal.Quotient.lift p (algebraMap R (Localization M)) witt_subspace_eq_zero_lem_174
        (Ideal.Quotient.mk p r) = algebraMap D (Localization M) (algebraMap R D r) := by
      rw [Ideal.Quotient.lift_mk, IsScalarTower.algebraMap_apply R D (Localization M) r]
    rw [h1]
    exact IsLocalization.map_units (Localization M) ⟨algebraMap R D r, h_iff_hyp_92 r hrp⟩
  let _ : Algebra (FractionRing (R ⧸ p)) (Localization M) :=
    RingHom.toAlgebra (IsLocalization.lift h_ideal_le_hyp_8 : FractionRing (R ⧸ p) →+* Localization M)
  have : IsScalarTower R (FractionRing (R ⧸ p)) (Localization M) := by
    refine IsScalarTower.of_algebraMap_eq (fun r => ?_)
    have h3 : algebraMap R (FractionRing (R ⧸ p)) r
        = algebraMap (R ⧸ p) (FractionRing (R ⧸ p)) (Ideal.Quotient.mk p r) :=
      IsScalarTower.algebraMap_apply R (R ⧸ p) (FractionRing (R ⧸ p)) r
    rw [h3, RingHom.algebraMap_toAlgebra, IsLocalization.lift_eq, Ideal.Quotient.lift_mk]
  have : Algebra.EssFiniteType (FractionRing (R ⧸ p)) (Localization M) :=
    Algebra.EssFiniteType.of_comp R (FractionRing (R ⧸ p)) (Localization M)
  have : Algebra.FormallyUnramified (FractionRing (R ⧸ p)) (Localization M) := by
    apply Algebra.FormallyUnramified.of_restrictScalars (R := R)
  have h_step_hyp_18522 : IsField (Localization M) :=
    schemes_curves_prop_lem_1502 (FractionRing (R ⧸ p)) (Localization M)
  by_contra h_step_hyp_48448
  obtain ⟨y, h_step_hyp_55972, hy0⟩ : ∃ y ∈ Q, y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h_step_hyp_48448 ((Submodule.eq_bot_iff Q).mpr hcon)
  have hdisj : Disjoint (M : Set D) ((Q : Set D)) := by
    rw [Set.disjoint_left]
    intro z h_step_hyp_58938 h_step_hyp_31988
    rw [h_step_hyp_22732] at h_step_hyp_58938
    obtain ⟨r, hr, rfl⟩ := Submonoid.mem_map.mp h_step_hyp_58938
    exact hr (matrix_linear_eq_lem_12664 r h_step_hyp_31988)
  have hQP : (Q.map (algebraMap D (Localization M))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M (Localization M) Q hQ hdisj
  have hyL : algebraMap D (Localization M) y ≠ 0 := by
    intro h0
    refine hy0 (IsLocalization.injective (Localization M) h_step_hyp_39898 ?_)
    rw [h0, map_zero]
  obtain ⟨z, hz⟩ := h_step_hyp_18522.mul_inv_cancel hyL
  have hmem : algebraMap D (Localization M) y ∈ Q.map (algebraMap D (Localization M)) :=
    Ideal.mem_map_of_mem _ h_step_hyp_55972
  have matrix_linear_le_lem_796 : (1 : Localization M) ∈ Q.map (algebraMap D (Localization M)) := by
    rw [← hz]
    exact Ideal.mul_mem_right z _ hmem
  exact hQP.ne_top ((Ideal.eq_top_iff_one _).mpr matrix_linear_le_lem_796)

private theorem schemes_curves_eq_of_ideal_prime_lem (R : Type v) (S : Type w) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    (q q' : Ideal S) (hq : q.IsPrime) (hq' : q'.IsPrime) (hle : q ≤ q')
    (hc : q.comap (algebraMap R S) = q'.comap (algebraMap R S)) : q = q' := by
  have := hq
  have := hq'
  have : IsDomain (S ⧸ q) := Ideal.Quotient.isDomain q
  have : Algebra.FormallyUnramified R (S ⧸ q) :=
    Algebra.FormallyUnramified.of_surjective (Ideal.Quotient.mkₐ R q) Ideal.Quotient.mk_surjective
  have : Algebra.EssFiniteType S (S ⧸ q) :=
    Algebra.EssFiniteType.of_surjective (Ideal.Quotient.mkₐ S q) Ideal.Quotient.mk_surjective
  have : Algebra.EssFiniteType R (S ⧸ q) := Algebra.EssFiniteType.comp R S (S ⧸ q)
  have artin_galois_eq_lem_782 : ∀ r : R, algebraMap R (S ⧸ q) r = Ideal.Quotient.mk q (algebraMap R S r) :=
    fun r => IsScalarTower.algebraMap_apply R S (S ⧸ q) r
  have hQ : (q'.map (Ideal.Quotient.mk q)).IsPrime := by
    refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
    rw [Ideal.mk_ker]
    exact hle
  have hbot : q'.map (Ideal.Quotient.mk q) = ⊥ := by
    refine schemes_curves_eq_of_ideal_prime_lem_6 R (S ⧸ q) (q.comap (algebraMap R S))
      inferInstance ?_ (q'.map (Ideal.Quotient.mk q)) hQ ?_
    · intro r
      rw [artin_galois_eq_lem_782 r, Ideal.Quotient.eq_zero_iff_mem]
      exact Iff.rfl
    · intro r hr
      rw [artin_galois_eq_lem_782 r] at hr
      have hmem : algebraMap R S r ∈ q' := (Ideal.mem_quotient_iff_mem hle).mp hr
      rw [hc]
      exact hmem
  refine le_antisymm hle ?_
  intro z hz
  have h_eq_hyp_7932 : Ideal.Quotient.mk q z ∈ q'.map (Ideal.Quotient.mk q) := Ideal.mem_map_of_mem _ hz
  rw [hbot] at h_eq_hyp_7932
  exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp h_eq_hyp_7932)

private theorem prime_prop_lem_44 (R : Type v) (S : Type w) [CommRing R]
    [CommRing S] [Algebra R S] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S] :
    StrictMono (PrimeSpectrum.comap (algebraMap R S)) := by
  intro a b hab
  have hle : a.asIdeal ≤ b.asIdeal := hab.le
  refine lt_of_le_of_ne ?_ ?_
  · exact Ideal.comap_mono hle
  · intro heq
    refine absurd ?_ (ne_of_lt hab)
    exact PrimeSpectrum.ext (schemes_curves_eq_of_ideal_prime_lem R S a.asIdeal b.asIdeal a.isPrime b.isPrime hle
      (congrArg PrimeSpectrum.asIdeal heq))

theorem schemes_curves_le_lem_134 (R : Type v) (S : Type w)
    [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R]
    [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S]
    [Algebra.FormallyUnramified R S] :
    ringKrullDim S ≤ ringKrullDim R := by
  exact Order.krullDim_le_of_strictMono _ (prime_prop_lem_44 R S)

private theorem schemes_curves_prop_lem_1246 {A B R S : Type u} [CommRing A]
    [CommRing B] [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R]
    [IsNoetherianRing S] (φ : A →+* B) (cont_mem_lem_4 : A →+* R) (matrix_linear_eq_of_cont_lem_18 : B →+* S) (ψ : R →+* S)
    (IsMatrixLinearSubsetPred4 : Submonoid A) (ConvexMeasureNs1604 : Submonoid B) (hφ : RingHom.Etale φ)
    (h_step_hyp_29580 : @IsLocalization A _ IsMatrixLinearSubsetPred4 R _ cont_mem_lem_4.toAlgebra)
    (h_step_hyp_10808 : @IsLocalization B _ ConvexMeasureNs1604 S _ matrix_linear_eq_of_cont_lem_18.toAlgebra)
    (hcomm : ∀ a : A, ψ (cont_mem_lem_4 a) = matrix_linear_eq_of_cont_lem_18 (φ a)) (hlocal : IsLocalHom ψ) :
    ringKrullDim S ≤ ringKrullDim R := by
  let _ : Algebra A B := φ.toAlgebra
  let _ : Algebra A R := cont_mem_lem_4.toAlgebra
  let _ : Algebra B S := matrix_linear_eq_of_cont_lem_18.toAlgebra
  let _ : Algebra R S := ψ.toAlgebra
  let _ : Algebra A S := (matrix_linear_eq_of_cont_lem_18.comp φ).toAlgebra
  have : IsLocalization IsMatrixLinearSubsetPred4 R := h_step_hyp_29580
  have : IsLocalization ConvexMeasureNs1604 S := h_step_hyp_10808
  have : Algebra.Etale A B := hφ
  have : IsLocalHom (algebraMap R S) := hlocal
  have : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun a => (hcomm a).symm
  have : Algebra.FormallyUnramified A B := inferInstance
  have : Algebra.FiniteType A B := inferInstance
  have : Algebra.EssFiniteType A B := inferInstance
  have : Algebra.FormallyUnramified B S := Algebra.FormallyUnramified.of_isLocalization (M := ConvexMeasureNs1604)
  have : Algebra.EssFiniteType B S := Algebra.EssFiniteType.of_isLocalization S ConvexMeasureNs1604
  have : Algebra.FormallyUnramified A S := Algebra.FormallyUnramified.comp A B S
  have : Algebra.EssFiniteType A S := Algebra.EssFiniteType.comp A B S
  have : Algebra.FormallyUnramified R S := Algebra.FormallyUnramified.localization_base IsMatrixLinearSubsetPred4
  have : Algebra.EssFiniteType R S := Algebra.EssFiniteType.of_comp A R S
  exact schemes_curves_le_lem_134 R S

theorem schemes_curves_le_of_scheme_lem_62 {Y W : Scheme.{u}} (f : Y ⟶ W)
    [AlgebraicGeometry.Etale f] (y : Y) [IsNoetherianRing (Y.presheaf.stalk y)]
    [IsNoetherianRing (W.presheaf.stalk (f.base y))] :
    ringKrullDim (Y.presheaf.stalk y) ≤ ringKrullDim (W.presheaf.stalk (f.base y)) := by
  have hf : AlgebraicGeometry.Etale f := inferInstance
  obtain ⟨U, hxU, hU⟩ := Scheme.schemes_curves_mem_of_scheme_lem_38 (X := W) (f.base y)
  obtain ⟨V₀, h_step_hyp_36866, h_step_hyp_53970⟩ := Scheme.schemes_curves_mem_of_scheme_lem_38 (X := Y) y
  have h_mem_hyp_1954 : y ∈ (V₀ ⊓ f ⁻¹ᵁ U : Y.Opens) := ⟨h_step_hyp_36866, hxU⟩
  obtain ⟨g, h_step_hyp_3412, hyg⟩ :=
    h_step_hyp_53970.exists_basicOpen_le (⟨y, h_mem_hyp_1954⟩ : (V₀ ⊓ f ⁻¹ᵁ U : Y.Opens)) h_step_hyp_36866
  have hV : IsAffineOpen (Y.basicOpen g) := h_step_hyp_53970.basicOpen g
  have hVU : Y.basicOpen g ≤ f ⁻¹ᵁ U := le_trans h_step_hyp_3412 inf_le_right
  have hyV : y ∈ Y.basicOpen g := hyg
  have h_step_hyp_46676 : f.appLE U (Y.basicOpen g) hVU ≫ Y.presheaf.germ (Y.basicOpen g) y hyV
      = W.presheaf.germ U (f.base y) hxU ≫ f.stalkMap y := by
    simp [Scheme.Hom.appLE]
  have h_step_hyp_29918 : RingHom.Etale (f.appLE U (Y.basicOpen g) hVU).hom :=
    AlgebraicGeometry.HasRingHomProperty.appLE (P := @AlgebraicGeometry.Etale) f hf
      ⟨U, hU⟩ ⟨Y.basicOpen g, hV⟩ hVU
  refine schemes_curves_prop_lem_1246 (f.appLE U (Y.basicOpen g) hVU).hom
    (W.presheaf.germ U (f.base y) hxU).hom
    (Y.presheaf.germ (Y.basicOpen g) y hyV).hom (f.stalkMap y).hom
    (hU.primeIdealOf ⟨f.base y, hxU⟩).asIdeal.primeCompl
    (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl h_step_hyp_29918
    (hU.isLocalization_stalk ⟨f.base y, hxU⟩)
    (hV.isLocalization_stalk ⟨y, hyV⟩) (fun a => ?_) inferInstance
  exact congrArg (fun t : Γ(W, U) ⟶ Y.presheaf.stalk y => t.hom a) h_step_hyp_46676.symm

theorem schemes_curves_le_of_scheme_lem_118 {V P : Scheme.{u}} (f : V ⟶ P)
    [AlgebraicGeometry.Etale f] [AlgebraicGeometry.IsLocallyNoetherian P] :
    topologicalKrullDim ↥V ≤ topologicalKrullDim ↥P := by
  have : AlgebraicGeometry.IsLocallyNoetherian V :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian f
  refine schemes_curves_le_of_scheme_lem_74 V
    (topologicalKrullDim ↥P) ?_
  intro y
  have : IsNoetherianRing (V.presheaf.stalk y) := inferInstance
  have : IsNoetherianRing (P.presheaf.stalk (f.base y)) := inferInstance
  exact le_trans (schemes_curves_le_of_scheme_lem_62 f y)
    (schemes_curves_le_of_scheme_lem_52 P (f.base y))

theorem schemes_curves_le_of_scheme_lem_70 {V P : Scheme.{u}} (f : V ⟶ P)
    [AlgebraicGeometry.Etale f] [AlgebraicGeometry.IsLocallyNoetherian P]
    (hP : topologicalKrullDim ↥P < ⊤) :
    schemeSchemeDef_8 V ≤ schemeSchemeDef_8 P :=
  schemes_curves_le_of_scheme_lem_4 _ _ (schemes_curves_le_of_scheme_lem_118 f) hP

private theorem schemes_curves_prop_of_scheme_lem_662 {k : Type u} [Field k]
    {P : Scheme.{u}} (polynomial_rings_eq_lem_3520 : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth polynomial_rings_eq_lem_3520] :
    AlgebraicGeometry.IsLocallyNoetherian P := by
  refine ⟨fun U => ?_⟩
  exact @schemes_curves_prop_lem_690 k _ _ P polynomial_rings_eq_lem_3520 _ U (schemesCurvesDef_540 k polynomial_rings_eq_lem_3520 U.1)
    (schemes_curves_eq_of_scheme_lem_832 k polynomial_rings_eq_lem_3520 U.1)

theorem schemes_curves_le_of_scheme_lem_26 {k : Type u} [Field k] {V P : Scheme.{u}}
    (polynomial_rings_eq_lem_3520 : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth polynomial_rings_eq_lem_3520] (f : V ⟶ P)
    [AlgebraicGeometry.Etale f] :
    topologicalKrullDim ↥V ≤ topologicalKrullDim ↥P := by
  have : AlgebraicGeometry.IsLocallyNoetherian P :=
    schemes_curves_prop_of_scheme_lem_662 polynomial_rings_eq_lem_3520
  exact schemes_curves_le_of_scheme_lem_118 f

theorem schemes_curves_le_of_scheme_lem_106 {k : Type u} [Field k] {V P : Scheme.{u}}
    (polynomial_rings_eq_lem_3520 : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth polynomial_rings_eq_lem_3520] (f : V ⟶ P)
    [AlgebraicGeometry.Etale f] (hP : topologicalKrullDim ↥P < ⊤) :
    schemeSchemeDef_8 V ≤ schemeSchemeDef_8 P :=
  schemes_curves_le_of_scheme_lem_4 _ _
    (schemes_curves_le_of_scheme_lem_26 polynomial_rings_eq_lem_3520 f) hP

private theorem schemes_curves_le_of_prime_lem (R S : Type u) [CommRing R] [CommRing S]
    (h : ∀ l : LTSeries (PrimeSpectrum R), ∃ l' : LTSeries (PrimeSpectrum S),
      l.length = l'.length) :
    ringKrullDim R ≤ ringKrullDim S := by
  show (⨆ l : LTSeries (PrimeSpectrum R), (l.length : WithBot ℕ∞)) ≤ ringKrullDim S
  refine iSup_le fun l => ?_
  obtain ⟨l', hl'⟩ := h l
  rw [hl']
  exact Order.LTSeries.length_le_krullDim l'

private theorem prime_le_lem_28 (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.HasGoingDown R S] (p : PrimeSpectrum R) (Q : PrimeSpectrum S)
    (h : p ≤ PrimeSpectrum.comap (algebraMap R S) Q) :
    ∃ P : PrimeSpectrum S, P ≤ Q ∧ PrimeSpectrum.comap (algebraMap R S) P = p := by
  rcases eq_or_lt_of_le h with heq | hlt
  · exact ⟨Q, le_rfl, heq.symm⟩
  · obtain ⟨hgd⟩ := (inferInstance : Algebra.HasGoingDown R S)
    have hle : p.asIdeal ≤ Ideal.comap (algebraMap R S) Q.asIdeal := by
      have h1 := (PrimeSpectrum.asIdeal_le_asIdeal p
        (PrimeSpectrum.comap (algebraMap R S) Q)).mpr (le_of_lt hlt)
      rwa [PrimeSpectrum.comap_asIdeal] at h1
    have coeff_ne_zero_of_val_lem : p.asIdeal ≠ Ideal.comap (algebraMap R S) Q.asIdeal := by
      intro h_zmod_eq_hyp_14
      have h_step_hyp_26834 : p = PrimeSpectrum.comap (algebraMap R S) Q := by
        apply PrimeSpectrum.ext
        rw [PrimeSpectrum.comap_asIdeal]
        exact h_zmod_eq_hyp_14
      exact (ne_of_lt hlt) h_step_hyp_26834
    have hlt' : p.asIdeal < Ideal.under R Q.asIdeal := lt_of_le_of_ne hle coeff_ne_zero_of_val_lem
    obtain ⟨P, hPQ, hPp, h_step_hyp_27410⟩ := hgd Q.asIdeal hlt'
    refine ⟨⟨P, hPp⟩, (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp hPQ, ?_⟩
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.comap_asIdeal]
    exact h_step_hyp_27410.over.symm

private theorem prime_le_lem_82 (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.HasGoingDown R S] :
    ∀ (n : ℕ) (l : LTSeries (PrimeSpectrum R)), l.length = n → ∀ Q : PrimeSpectrum S,
      l.last ≤ PrimeSpectrum.comap (algebraMap R S) Q →
      ∃ l' : LTSeries (PrimeSpectrum S), l'.length = n ∧ l'.last ≤ Q ∧
        PrimeSpectrum.comap (algebraMap R S) l'.last = l.last := by
  intro n
  induction n with
  | zero =>
      intro l _hl Q hQ
      obtain ⟨P, hPQ, hPc⟩ := prime_le_lem_28 R S l.last Q hQ
      exact ⟨RelSeries.singleton _ P, rfl, hPQ, hPc⟩
  | succ n ih =>
      intro l hl Q hQ
      obtain ⟨P, hPQ, hPc⟩ := prime_le_lem_28 R S l.last Q hQ
      have coeff_ne_zero_of_val_lem : l.length ≠ 0 := by rw [hl]; exact Nat.succ_ne_zero n
      have hlen : l.eraseLast.length = n := by
        have h1 : l.eraseLast.length = l.length - 1 := RelSeries.eraseLast_length l
        omega
      have hlt : l.eraseLast.last < l.last := RelSeries.eraseLast_last_rel_last l coeff_ne_zero_of_val_lem
      have hle : l.eraseLast.last ≤ PrimeSpectrum.comap (algebraMap R S) P := by
        rw [hPc]
        exact le_of_lt hlt
      obtain ⟨l'', h_step_hyp_2158, h_step_hyp_40222, prop_fld_290⟩ := ih l.eraseLast hlen P hle
      have hstrict : l''.last < P := by
        refine lt_of_le_of_ne h_step_hyp_40222 ?_
        intro h_zmod_eq_hyp_14
        rw [h_zmod_eq_hyp_14, hPc] at prop_fld_290
        exact (ne_of_lt hlt) prop_fld_290.symm
      refine ⟨l''.snoc P hstrict, ?_, ?_, ?_⟩
      · rw [RelSeries.snoc_length, h_step_hyp_2158]
      · rw [RelSeries.last_snoc]
        exact hPQ
      · rw [RelSeries.last_snoc]
        exact hPc

private theorem schemes_curves_le_lem_100 (R S : Type u) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Module.Flat R S] : ringKrullDim R ≤ ringKrullDim S := by
  have : Algebra.HasGoingDown R S := Algebra.HasGoingDown.of_flat
  refine schemes_curves_le_of_prime_lem R S ?_
  intro l
  have h_step_hyp_23672 : (IsLocalRing.maximalIdeal S).IsPrime :=
    (IsLocalRing.maximalIdeal.isMaximal S).isPrime
  let Q : PrimeSpectrum S := ⟨IsLocalRing.maximalIdeal S, h_step_hyp_23672⟩
  have h_ideal_norm_ideal_le_hyp_10 : l.last.asIdeal ≤ (PrimeSpectrum.comap (algebraMap R S) Q).asIdeal := by
    rw [PrimeSpectrum.comap_asIdeal]
    intro a ha
    rw [Ideal.mem_comap]
    have ha' : a ∈ IsLocalRing.maximalIdeal R :=
      IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top l.last.isPrime) ha
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha'
    show (algebraMap R S) a ∈ IsLocalRing.maximalIdeal S
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact ha' (IsLocalHom.map_nonunit a hu)
  obtain ⟨l', hl', -, -⟩ :=
    prime_le_lem_82 R S l.length l rfl Q
      ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp h_ideal_norm_ideal_le_hyp_10)
  exact ⟨l', hl'.symm⟩

private theorem schemes_curves_le_of_scheme_lem_94 {X Y : Scheme.{u}} (f : Y ⟶ X)
    [AlgebraicGeometry.Smooth f] (y : Y) :
    ringKrullDim (X.presheaf.stalk (f.base y)) ≤ ringKrullDim (Y.presheaf.stalk y) := by
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat f := inferInstance
  let _ : Algebra ↥(X.presheaf.stalk (f.base y)) ↥(Y.presheaf.stalk y) :=
    (Scheme.Hom.stalkMap f y).hom.toAlgebra
  have : Module.Flat ↥(X.presheaf.stalk (f.base y)) ↥(Y.presheaf.stalk y) :=
    AlgebraicGeometry.Flat.stalkMap f y
  have : IsLocalHom
      (algebraMap ↥(X.presheaf.stalk (f.base y)) ↥(Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (Scheme.Hom.stalkMap f y).hom)
  exact schemes_curves_le_lem_100 _ _

theorem schemes_curves_le_of_surj_scheme_lem {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (f : Y ⟶ X)
    [AlgebraicGeometry.Smooth f] [AlgebraicGeometry.Surjective f]
    [AlgebraicGeometry.IsLocallyNoetherian Y] :
    topologicalKrullDim ↥X ≤ topologicalKrullDim ↥Y := by
  refine schemes_curves_le_of_scheme_lem_74 X (topologicalKrullDim ↥Y) ?_
  intro x
  obtain ⟨y, rfl⟩ := f.surjective x
  exact le_trans (schemes_curves_le_of_scheme_lem_94 f y)
    (schemes_curves_le_of_scheme_lem_52 Y y)

private theorem surj_prop_of_scheme_lem_12 {k K : Type u} [Field k] [Field K]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (f : k →+* K) :
    Function.Surjective (pullback.fst p (schemesCurvesDef_646 k K f)).base := by
  have hsq := schemes_curves_prop_of_scheme_lem_460 p (CommRingCat.ofHom f)
  have hS : AlgebraicGeometry.Surjective (schemesCurvesDef_646 k K f) :=
    SchemesCurvesNs936.val_fld_3386 k K f
  have : AlgebraicGeometry.Surjective (pullback.fst p (schemesCurvesDef_646 k K f)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Surjective) hsq hS
  exact Scheme.Hom.surjective _

private theorem schemes_curves_eq_of_surj_scheme_lem_6 {k K : Type u} [Field k] [Field K]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (hsurj : Function.Surjective (pullback.fst p (Spec.map φ)).base) :
    topologicalKrullDim ↥(pullback p (Spec.map φ)) = topologicalKrullDim ↥X := by
  have : AlgebraicGeometry.IsLocallyNoetherian X :=
    schemes_curves_prop_of_scheme_lem_662 p
  have : AlgebraicGeometry.IsLocallyNoetherian (pullback p (Spec.map φ)) :=
    schemes_curves_prop_of_scheme_lem_662 (pullback.snd p (Spec.map φ))
  refine le_antisymm ?_ ?_
  · refine schemes_curves_le_of_scheme_lem_74 _ _ ?_
    intro y
    obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := schemes_curves_exists_of_scheme_lem_12 p ((pullback.fst p (Spec.map φ)).base y)
    obtain ⟨V, -, c', -, hyV, -⟩ := schemes_curves_prop_of_scheme_lem_390 p φ c y hxU
    exact le_trans
      (schemes_curves_le_of_scheme_lem_128 (pullback.snd p (Spec.map φ)) c' y hyV)
      (schemes_curves_le_of_scheme_lem_66 p c hU
        ⟨(pullback.fst p (Spec.map φ)).base y, hxU⟩)
  · refine schemes_curves_le_of_scheme_lem_74 _ _ ?_
    intro x
    obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := schemes_curves_exists_of_scheme_lem_12 p x
    obtain ⟨y, rfl⟩ := hsurj x
    obtain ⟨V, -, c', h_step_hyp_28078, hyV, -⟩ := schemes_curves_prop_of_scheme_lem_390 p φ c y hxU
    exact le_trans (schemes_curves_le_of_scheme_lem_128 p c _ hxU)
      (schemes_curves_le_of_scheme_lem_66 (pullback.snd p (Spec.map φ)) c' h_step_hyp_28078 ⟨y, hyV⟩)

theorem schemes_curves_eq_of_scheme_lem_854 {k K : Type u} [Field k] [Field K]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (f : k →+* K) :
    topologicalKrullDim ↥(pullback p (schemesCurvesDef_646 k K f)) = topologicalKrullDim ↥X :=
  schemes_curves_eq_of_surj_scheme_lem_6 p (CommRingCat.ofHom f)
    (surj_prop_of_scheme_lem_12 p f)

theorem SchemesCurvesNs932.schemes_curves_eq_lem_3808 (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs) (L : Type u) [Field L]
    [CharZero L] (f : T.base →+* L) :
    (T.injDef L f).dim = T.dim := by
  have : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := hT.smooth
  have h : topologicalKrullDim ↥(T.injDef L f).scheme = topologicalKrullDim ↥T.scheme :=
    schemes_curves_eq_of_scheme_lem_854 T.schemesCurvesDef_52 f
  exact schemes_curves_eq_of_scheme_lem_862 h

end SchemesCurvesNs936
