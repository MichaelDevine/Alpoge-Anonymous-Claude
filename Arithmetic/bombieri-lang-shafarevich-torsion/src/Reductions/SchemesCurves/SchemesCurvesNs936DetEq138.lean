import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936AdaptedIdealMem86
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936CriterionSubmoduleNeCard
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq484
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

theorem det_eq_lem_138 {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι K V) (j : ι) (v : V) :
    e.det (Function.update (⇑e) j v) = e.repr v j := by
  have key : ∀ b : ι → K, (Matrix.updateCol (1 : Matrix ι ι K) j b).det = b j := by
    intro b
    have h : (Matrix.cramer (1 : Matrix ι ι K)) b j
        = (Matrix.updateCol (1 : Matrix ι ι K) j b).det := by
      rw [Matrix.cramer_apply]
    rw [← h]
    simp [Matrix.cramer_one]
  have hm : e.toMatrix (Function.update (⇑e) j v)
      = Matrix.updateCol (1 : Matrix ι ι K) j (fun i => e.repr v i) := by
    ext i l
    rw [Module.Basis.toMatrix_apply, Matrix.updateCol_apply, Function.update_apply]
    by_cases hl : l = j
    · simp [hl]
    · rcases eq_or_ne i l with rfl | artin_galois_eq_lem_4524
      · simp [hl, Module.Basis.repr_self]
      · simp [hl, Module.Basis.repr_self, Matrix.one_apply_ne artin_galois_eq_lem_4524, Ne.symm artin_galois_eq_lem_4524]
  rw [Module.Basis.det_apply, hm]
  exact key _

theorem ideal_sum_mem_lem {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (y : ι → R) (S : Finset ι) (a : ι → R) (j : ι) (hj : j ∈ S) (ha : IsUnit (a j)) :
    Ideal.span (Function.update y j (∑ i ∈ S, a i * y i) '' (S : Set ι)) =
      Ideal.span (y '' (S : Set ι)) := by
  have h_step_hyp_364 : Function.update y j (∑ t ∈ S, a t * y t) j = ∑ t ∈ S, a t * y t := by
    simp
  have h_step_hyp_16570 : ∀ i : ι, i ≠ j →
      Function.update y j (∑ t ∈ S, a t * y t) i = y i := by
    intro i hi
    rw [Function.update_apply, if_neg hi]
  have hsplit : ∑ t ∈ S, a t * y t = a j * y j + ∑ t ∈ S.erase j, a t * y t :=
    (Finset.add_sum_erase S (fun t => a t * y t) hj).symm
  have artin_galois_eq_lem_6348 : ∀ i ∈ S, Function.update y j (∑ t ∈ S, a t * y t) i
      ∈ Ideal.span (y '' (S : Set ι)) := by
    intro i hi
    by_cases h : i = j
    · rw [h, h_step_hyp_364]
      exact Ideal.sum_mem _ fun t ht =>
        Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_image_of_mem y (Finset.mem_coe.mpr ht)))
    · rw [h_step_hyp_16570 i h]
      exact Ideal.subset_span (Set.mem_image_of_mem y (Finset.mem_coe.mpr hi))
  have h_mem_hyp_2342 : a j * y j ∈
      Ideal.span (Function.update y j (∑ t ∈ S, a t * y t) '' (S : Set ι)) := by
    have h1 : a j * y j
        = Function.update y j (∑ t ∈ S, a t * y t) j - ∑ t ∈ S.erase j, a t * y t := by
      rw [h_step_hyp_364, hsplit]; ring
    rw [h1]
    refine Submodule.sub_mem _
      (Ideal.subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hj))) ?_
    refine Ideal.sum_mem _ fun t ht => Ideal.mul_mem_left _ _ ?_
    rw [← h_step_hyp_16570 t (Finset.ne_of_mem_erase ht)]
    exact Ideal.subset_span
      (Set.mem_image_of_mem _ (Finset.mem_coe.mpr (Finset.mem_of_mem_erase ht)))
  have core_arithmetic_eq_of_matrix_lem_356 : ∀ i ∈ S, y i ∈
      Ideal.span (Function.update y j (∑ t ∈ S, a t * y t) '' (S : Set ι)) := by
    intro i hi
    by_cases h : i = j
    · obtain ⟨u, hu⟩ := ha
      have h_step_hyp_59288 : y j = (↑u⁻¹ : R) * (a j * y j) := by
        rw [← mul_assoc, ← hu, Units.inv_mul, one_mul]
      rw [h, h_step_hyp_59288]
      exact Ideal.mul_mem_left _ _ h_mem_hyp_2342
    · rw [← h_step_hyp_16570 i h]
      exact Ideal.subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hi))
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨i, hi, rfl⟩
    exact SetLike.mem_coe.mpr (artin_galois_eq_lem_6348 i (Finset.mem_coe.mp hi))
  · rintro _ ⟨i, hi, rfl⟩
    exact SetLike.mem_coe.mpr (core_arithmetic_eq_of_matrix_lem_356 i (Finset.mem_coe.mp hi))

theorem schemes_curves_prop_of_mvpoly_poly_lem_100 {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Type*} [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    {S' : Type*} [CommRing S'] [Algebra S S'] [Algebra k S'] [IsScalarTower k S S']
    (M : Submonoid S) [IsLocalization M S'] (v : ι → S)
    (h : IsUnit (algebraMap S S'
      ((SchemesCurvesNs228.schemesCurvesDef_34 k ι S).det
        fun i : ι => KaehlerDifferential.D k S (v i)))) :
    ∃ e : Module.Basis ι S' (KaehlerDifferential k S'),
      IsUnit (e.det fun i : ι =>
        KaehlerDifferential.D k S' (algebraMap S S' (v i))) := by
  let h_step_hyp_29802 : Algebra (MvPolynomial ι k) S' :=
    ((algebraMap S S').comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have h_step_hyp_38148 : IsScalarTower (MvPolynomial ι k) S S' :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_hyp_5114 : IsScalarTower k (MvPolynomial ι k) S' :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k S S' x,
        IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S x]
      rfl
  have h_step_hyp_60160 : Algebra.FormallyEtale S S' :=
    Algebra.FormallyEtale.of_isLocalization (M := M)
  have h_step_hyp_38820 : Algebra.FormallyEtale (MvPolynomial ι k) S' :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S S'
  refine ⟨SchemesCurvesNs228.schemesCurvesDef_34 k ι S', ?_⟩
  rw [← SchemesCurvesNs228.schemes_curves_eq_of_det_lem k ι S S' v]
  exact h

theorem schemes_curves_prop_of_ideal_scheme_lem_368 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (f : Γ(X, U))
    (hf : f ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) : x ∉ X.basicOpen f := by
  intro hmem
  have h1 : hU.fromSpec.base (hU.primeIdealOf ⟨x, hx⟩) = x :=
    hU.fromSpec_primeIdealOf ⟨x, hx⟩
  have h2 : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen f := by
    show hU.fromSpec.base (hU.primeIdealOf ⟨x, hx⟩) ∈ X.basicOpen f
    rw [h1]
    exact hmem
  rw [hU.fromSpec_preimage_basicOpen] at h2
  exact (PrimeSpectrum.mem_basicOpen f _).mp h2 hf

private theorem ideal_eq_of_scheme_lem_32 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    Ideal.map (X.presheaf.germ U x hx).hom (hU.primeIdealOf ⟨x, hx⟩).asIdeal =
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  let h_step_hyp_7900 : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hx).hom.toAlgebra
  have h_prime_hyp_24 : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  have h : Ideal.map (algebraMap Γ(X, U) (X.presheaf.stalk x))
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal = IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    IsLocalization.AtPrime.map_eq_maximalIdeal (hU.primeIdealOf ⟨x, hx⟩).asIdeal
      (X.presheaf.stalk x)
  exact h

theorem supp_mem_of_ideal_scheme_lem_2 {X : Scheme.{u}} (D : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U)
    (h : D.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) : x ∈ D.support := by
  rw [ideal_supp_iff_lem, ideal_eq_lem_140 D x ⟨U, hU⟩ hx]
  refine le_trans (Ideal.map_mono h) ?_
  exact le_of_eq (ideal_eq_of_scheme_lem_32 hU hx)

private theorem schemes_curves_eq_of_scheme_lem_448 {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact Scheme.schemes_curves_eq_of_scheme_lem_1036 ..

private theorem schemes_curves_eq_of_ideal_scheme_lem_530 {X₁ : Scheme.{u}} (V : X₁.Opens)
    {J₁ J₂ : Ideal Γ(X₁, V)}
    (matrix_eq_zero_lem_168 : Ideal.map V.topIso.inv.hom J₁ = Ideal.map V.topIso.inv.hom J₂) : J₁ = J₂ := by
  have coreArithmeticDef_2274 : (V.topIso.hom.hom).comp (V.topIso.inv.hom) = RingHom.id _ := by
    ext x
    exact V.topIso.inv_hom_id_apply x
  have key : ∀ J : Ideal Γ(X₁, V),
      Ideal.map V.topIso.hom.hom (Ideal.map V.topIso.inv.hom J) = J := by
    intro J
    rw [Ideal.map_map, coreArithmeticDef_2274, Ideal.map_id]
  rw [← key J₁, matrix_eq_zero_lem_168, key J₂]

theorem ideal_eq_of_scheme_lem_54 {X : Scheme.{u}} (D : X.IdealSheafData) {U U' : X.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (h : U' ≤ U) (s : Set Γ(X, U))
    (hs : D.ideal ⟨U, hU⟩ = Ideal.span s) :
    D.ideal ⟨U', hU'⟩ = Ideal.span ((X.presheaf.map (homOfLE h).op).hom '' s) := by
  have h_scheme_hyp_36 : IsAffine U'.toScheme := hU'
  have htop : IsAffineOpen (⊤ : (U'.toScheme).Opens) := isAffineOpen_top U'.toScheme
  have e2 : (⊤ : (U'.toScheme).Opens) ≤ U'.ι ⁻¹ᵁ U' := by
    intro x _
    exact x.2
  have e1 : (⊤ : (U'.toScheme).Opens) ≤ U'.ι ⁻¹ᵁ U := by
    intro x _
    exact h x.2
  have artin_galois_eq_lem_6348 : (D.comap U'.ι).ideal ⟨⊤, htop⟩
      = Ideal.map (U'.ι.appLE U ⊤ e1).hom (D.ideal ⟨U, hU⟩) :=
    D.schemes_curves_eq_of_ideal_lem_278 U'.ι ⟨U, hU⟩ ⟨⊤, htop⟩ e1
  have core_arithmetic_eq_of_matrix_lem_356 : (D.comap U'.ι).ideal ⟨⊤, htop⟩
      = Ideal.map (U'.ι.appLE U' ⊤ e2).hom (D.ideal ⟨U', hU'⟩) :=
    D.schemes_curves_eq_of_ideal_lem_278 U'.ι ⟨U', hU'⟩ ⟨⊤, htop⟩ e2
  have happ : U'.ι.appLE U ⊤ e1 = X.presheaf.map (homOfLE h).op ≫ U'.ι.appLE U' ⊤ e2 := by
    rw [Scheme.Hom.map_appLE]
  have h_eq_hyp_1326 : D.ideal ⟨U', hU'⟩
      = Ideal.map (X.presheaf.map (homOfLE h).op).hom (D.ideal ⟨U, hU⟩) := by
    refine schemes_curves_eq_of_ideal_scheme_lem_530 U' ?_
    rw [← schemes_curves_eq_of_scheme_lem_448 U' e2, ← core_arithmetic_eq_of_matrix_lem_356, artin_galois_eq_lem_6348, happ, CommRingCat.hom_comp,
      ← Ideal.map_map]
  rw [h_eq_hyp_1326, hs, Ideal.map_span]

def IsIdealSchemePropPred18 {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m) (convexMeasureDef_462 : ℕ → Option (Fin m))
    (N : List X.IdealSheafData) : Prop :=
  ∀ i : ℕ, ∀ hi : i < N.length,
    (convexMeasureDef_462 i = none → idealSchemeIdealDef_4 (N[i]'hi) U = ⊤) ∧
    (∀ j : Fin m, convexMeasureDef_462 i = some j → idealSchemeIdealDef_4 (N[i]'hi) U = c.mvpolyPolyIdealDef_54 {j})

def IsIdealSuppSchemeExistsPred {m : ℕ} (convexMeasureDef_462 : ℕ → Option (Fin m)) (n : ℕ) : Prop :=
  ∀ i i' : ℕ, i < n → i' < n → ∀ j : Fin m, convexMeasureDef_462 i = some j → convexMeasureDef_462 i' = some j → i = i'

theorem schemes_curves_exists_of_ideal_supp_lem {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z H : X.IdealSheafData) (N : List X.IdealSheafData)
    (hN : SchemesCurvesNs108 p (H :: N)) (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z N) (h_mem_hyp_2262 : H ≤ Z)
    (x : X) (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : x ∈ U) (m : ℕ) (c : SchemesCurvesNs632 p U m)
      (convexMeasureDef_462 : ℕ → Option (Fin m)) (S : Finset (Fin m)) (m' : ℕ) (c' : SchemesCurvesNs632 p U m')
      (ideal_zmod_eventually_lem : Fin m') (IsCombinatoricsGraphLtPred34 : ℕ → Option (Fin m')),
      idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S ∧
      idealSchemeIdealDef_4 H U = c'.mvpolyPolyIdealDef_54 {ideal_zmod_eventually_lem} ∧
      IsIdealSchemePropPred18 c convexMeasureDef_462 N ∧
      IsIdealSuppSchemeExistsPred convexMeasureDef_462 N.length ∧
      IsIdealSchemePropPred18 c' (fun i => IsCombinatoricsGraphLtPred34 (i + 1)) N ∧
      (∀ i : ℕ, i < N.length → IsCombinatoricsGraphLtPred34 (i + 1) ≠ some ideal_zmod_eventually_lem) := by
  obtain ⟨U₁, h_step_hyp_15262, m₁, c₁, a₁, S₁, h_inj_hyp_18, h_step_hyp_17956, h_step_hyp_43300, h_step_hyp_6310⟩ := IsConvexMeasureExistsPred82.convex_measure_exists_lem_112 hx
  have h_eq_hyp_5118 := ((schemes_curves_prop_of_ideal_scheme_lem_582 p (H :: N)).mp hN).2 x
  obtain ⟨U₂, h_step_hyp_19046, m₂, c₂, a₂, h_inj_hyp_12, h_step_hyp_48630, h_step_hyp_45482⟩ := h_eq_hyp_5118.convex_measure_exists_lem_112
  obtain ⟨V, h_step_hyp_28078, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset (U := U₁ ⊓ U₂) ⟨h_step_hyp_15262, h_step_hyp_19046⟩
  have h_le_hyp_1590 : V ≤ U₁ := le_trans hVW inf_le_left
  have h_le_hyp_3426 : V ≤ U₂ := le_trans hVW inf_le_right
  have hlen0 : 0 < (H :: N).length := by simp
  have h_supp_mem_hyp_56 : x ∈ H.support := Scheme.IdealSheafData.support_antitone h_mem_hyp_2262 hx
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ : ∃ ideal_zmod_eventually_lem : Fin m₂, a₂ 0 = some ideal_zmod_eventually_lem := by
    cases h_mem_hyp_3830 : a₂ 0 with
    | none =>
        exfalso
        have h := h_step_hyp_48630 0 hlen0 h_mem_hyp_3830
        simp only [List.getElem_cons_zero] at h
        exact supp_prop_of_ideal_scheme_lem_2 H U₂ h x h_step_hyp_19046 h_supp_mem_hyp_56
    | some j => exact ⟨j, rfl⟩
  refine ⟨V, h_step_hyp_28078, hxV, m₁, c₁.core_arithmetic_prop_of_inj_lem h_le_hyp_1590, a₁, S₁, m₂, c₂.core_arithmetic_prop_of_inj_lem h_le_hyp_3426, ideal_zmod_eventually_lem, a₂,
    schemes_curves_eq_of_ideal_lem_314 h_le_hyp_1590 c₁ Z S₁ h_step_hyp_6310, ?_, ?_, ?_, ?_, ?_⟩
  · have h := h_step_hyp_45482 0 hlen0 ideal_zmod_eventually_lem hj0
    simp only [List.getElem_cons_zero] at h
    exact schemes_curves_eq_of_ideal_lem_314 h_le_hyp_3426 c₂ H {ideal_zmod_eventually_lem} h
  · intro i hi
    refine ⟨fun hn => ?_, fun j hs => ?_⟩
    · exact schemes_curves_eq_of_ideal_scheme_lem_806 (N[i]'hi) h_le_hyp_1590 (h_step_hyp_17956 i hi hn)
    · exact schemes_curves_eq_of_ideal_lem_314 h_le_hyp_1590 c₁ (N[i]'hi) {j} (h_step_hyp_43300 i hi j hs)
  · intro i i' hi hi' j h h'
    exact h_inj_hyp_18 i hi i' hi' j h h'
  · intro i hi
    have hi' : i + 1 < (H :: N).length := by
      simp only [List.length_cons]
      omega
    refine ⟨fun hn => ?_, fun j hs => ?_⟩
    · have h := h_step_hyp_48630 (i + 1) hi' hn
      simp only [List.getElem_cons_succ] at h
      exact schemes_curves_eq_of_ideal_scheme_lem_806 (N[i]'hi) h_le_hyp_3426 h
    · have h := h_step_hyp_45482 (i + 1) hi' j hs
      simp only [List.getElem_cons_succ] at h
      exact schemes_curves_eq_of_ideal_lem_314 h_le_hyp_3426 c₂ (N[i]'hi) {j} h
  · intro i hi hcon
    have hi' : i + 1 < (H :: N).length := by
      simp only [List.length_cons]
      omega
    have witt_subspace_eq_zero_lem_174 := h_inj_hyp_12 (i + 1) hi' 0 hlen0 ideal_zmod_eventually_lem hcon hj0
    omega

private theorem sum_mem_of_ideal_lem_18 {R : Type*} [CommRing R] {ι : Type*}
    [DecidableEq ι] (y : ι → R) (S : Finset ι) (z : R)
    (hz : z ∈ Ideal.span (y '' (S : Set ι))) :
    ∃ a : ι → R, z = ∑ j ∈ S, a j * y j := by
  classical
  have hle : Ideal.span (y '' (S : Set ι)) ≤
      ({ carrier := {w : R | ∃ a : ι → R, w = ∑ j ∈ S, a j * y j}
         add_mem' := by
           rintro u v ⟨artinGaloisDef_260, rfl⟩ ⟨IsIntegralExistsPred, rfl⟩
           refine ⟨fun i => artinGaloisDef_260 i + IsIntegralExistsPred i, ?_⟩
           rw [← Finset.sum_add_distrib]
           exact Finset.sum_congr rfl fun i _ => by ring
         zero_mem' := ⟨0, by simp⟩
         smul_mem' := by
           rintro r u ⟨artinGaloisDef_260, rfl⟩
           refine ⟨fun i => r * artinGaloisDef_260 i, ?_⟩
           rw [smul_eq_mul, Finset.mul_sum]
           exact Finset.sum_congr rfl fun i _ => by ring } : Ideal R) := by
    rw [Ideal.span_le]
    rintro w ⟨j, hj, rfl⟩
    have h_mem_hyp_3684 : j ∈ S := Finset.mem_coe.mp hj
    refine ⟨fun i => if i = j then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single_of_mem j h_mem_hyp_3684]
    · simp
    · intro i _ hij
      simp [hij]
  exact hle hz

private theorem ideal_eq_of_scheme_lem_16 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} (hU : IsAffineOpen U) {m : ℕ}
    (c : SchemesCurvesNs632 p U m) (I : X.IdealSheafData) (j : Fin m)
    (h : idealSchemeIdealDef_4 I U = c.mvpolyPolyIdealDef_54 {j}) :
    I.ideal ⟨U, hU⟩ = Ideal.span ({c.artinGaloisDef_50 j} : Set Γ(X, U)) := by
  rw [c.ideal_eq_lem_158 hU I {j} h, Finset.coe_singleton, Set.image_singleton]

theorem schemes_curves_prop_of_ideal_supp_lem_18 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) {m : ℕ} (c : SchemesCurvesNs632 p U m)
    (convexMeasureDef_462 : ℕ → Option (Fin m)) (S : Finset (Fin m)) {m' : ℕ} (c' : SchemesCurvesNs632 p U m')
    (ideal_zmod_eventually_lem : Fin m') (IsCombinatoricsGraphLtPred34 : ℕ → Option (Fin m')) (Z H : X.IdealSheafData)
    (N : List X.IdealSheafData)
    (h_step_hyp_54742 : x ∈ Z.support)
    (val_fld_5684 : IsIdealSchemePropPred18 c convexMeasureDef_462 N)
    (hZU : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (h_le_hyp_1604 : idealSchemeIdealDef_4 H U = c'.mvpolyPolyIdealDef_54 {ideal_zmod_eventually_lem})
    (h_step_hyp_11432 : IsIdealSchemePropPred18 c' (fun i => IsCombinatoricsGraphLtPred34 (i + 1)) N)
    (hj0 : ∀ i : ℕ, i < N.length → IsCombinatoricsGraphLtPred34 (i + 1) ≠ some ideal_zmod_eventually_lem)
    (h_mem_hyp_2262 : H ≤ Z) :
    ∃ a : Fin m → Γ(X, U),
      c'.artinGaloisDef_50 ideal_zmod_eventually_lem = ∑ j ∈ S, a j * c.artinGaloisDef_50 j ∧
      ∃ j ∈ S, a j ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal ∧
        ∀ i : ℕ, i < N.length → convexMeasureDef_462 i ≠ some j := by
  classical
  let h_step_hyp_18272 : Algebra k Γ(X, U) := schemesCurvesDef_540 k p U
  let h_step_hyp_4902 : Algebra (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) := c'.algebra
  have h_step_hyp_8108 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.mvpoly_poly_prop_lem
  have h_step_hyp_38820 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.mvpoly_poly_prop_lem_322 hU
  obtain ⟨D, hD1, hD0⟩ : ∃ D : Derivation k Γ(X, U) Γ(X, U),
      D (c'.artinGaloisDef_50 ideal_zmod_eventually_lem) = 1 ∧ ∀ t : Fin m', t ≠ ideal_zmod_eventually_lem → D (c'.artinGaloisDef_50 t) = 0 := by
    refine ⟨SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin m')) Γ(X, U) (ULift.up ideal_zmod_eventually_lem), ?_, ?_⟩
    · rw [← c'.schemes_curves_eq_lem_2532 ideal_zmod_eventually_lem]
      exact SchemesCurvesNs228.schemes_curves_eq_lem_2056 k (ULift.{u} (Fin m')) Γ(X, U)
        (ULift.up ideal_zmod_eventually_lem)
    · intro t ht
      rw [← c'.schemes_curves_eq_lem_2532 t]
      exact SchemesCurvesNs228.schemes_curves_eq_zero_lem_90 k (ULift.{u} (Fin m')) Γ(X, U)
        (ULift.up ideal_zmod_eventually_lem) (ULift.up t) (fun hcon => ht (congrArg ULift.down hcon).symm)
  have h_step_hyp_44170 : Z.ideal ⟨U, hU⟩ = Ideal.span (c.artinGaloisDef_50 '' (S : Set (Fin m))) :=
    c.ideal_eq_lem_158 hU Z S hZU
  have h_eq_hyp_3170 : Z.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    ideal_le_of_supp_lem Z hU hx h_step_hyp_54742
  have h_step_hyp_54798 : ∀ j ∈ S, c.artinGaloisDef_50 j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro j hj
    refine h_eq_hyp_3170 ?_
    rw [h_step_hyp_44170]
    exact Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
  have h_step_hyp_16036 : H.ideal ⟨U, hU⟩ = Ideal.span ({c'.artinGaloisDef_50 ideal_zmod_eventually_lem} : Set Γ(X, U)) :=
    ideal_eq_of_scheme_lem_16 hU c' H ideal_zmod_eventually_lem h_le_hyp_1604
  obtain ⟨a, ha⟩ : ∃ a : Fin m → Γ(X, U), c'.artinGaloisDef_50 ideal_zmod_eventually_lem = ∑ j ∈ S, a j * c.artinGaloisDef_50 j := by
    refine sum_mem_of_ideal_lem_18 c.artinGaloisDef_50 S (c'.artinGaloisDef_50 ideal_zmod_eventually_lem) ?_
    rw [← h_step_hyp_44170]
    refine h_mem_hyp_2262 ⟨U, hU⟩ ?_
    rw [h_step_hyp_16036]
    exact Ideal.subset_span rfl
  refine ⟨a, ha, ?_⟩
  by_cases hex : ∃ j ∈ S, a j ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal ∧
      ∀ i : ℕ, i < N.length → convexMeasureDef_462 i ≠ some j
  · exact hex
  · exfalso
    have h_step_hyp_3686 : ∀ j ∈ S, ∀ i : ℕ, i < N.length → convexMeasureDef_462 i = some j →
        D (c.artinGaloisDef_50 j) ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
      intro j h_mem_hyp_3684 i hi hli
      obtain ⟨-, hsome⟩ := val_fld_5684 i hi
      have h_ideal_eq_hyp_50 : (N[i]'hi).ideal ⟨U, hU⟩ = Ideal.span ({c.artinGaloisDef_50 j} : Set Γ(X, U)) :=
        ideal_eq_of_scheme_lem_16 hU c (N[i]'hi) j (hsome j hli)
      have h_abs_le_hyp_192 : (N[i]'hi).ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
        rw [h_ideal_eq_hyp_50, Ideal.span_le, Set.singleton_subset_iff]
        exact h_step_hyp_54798 j h_mem_hyp_3684
      obtain ⟨h_mem_hyp_3240, h_step_hyp_56400⟩ := h_step_hyp_11432 i hi
      cases hlv : IsCombinatoricsGraphLtPred34 (i + 1) with
      | none =>
          exact absurd (supp_mem_of_ideal_scheme_lem_2 (N[i]'hi) hU hx h_abs_le_hyp_192)
            (supp_prop_of_ideal_scheme_lem_2 (N[i]'hi) U (h_mem_hyp_3240 hlv) x hx)
      | some t =>
          have h_ne_hyp_102 : t ≠ ideal_zmod_eventually_lem := fun hcon =>
            hj0 i hi (hlv.trans (congrArg Option.some hcon))
          have h_ideal_eq_hyp_28 : (N[i]'hi).ideal ⟨U, hU⟩ = Ideal.span ({c'.artinGaloisDef_50 t} : Set Γ(X, U)) :=
            ideal_eq_of_scheme_lem_16 hU c' (N[i]'hi) t (h_step_hyp_56400 t hlv)
          have hct : c'.artinGaloisDef_50 t ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
            refine h_abs_le_hyp_192 ?_
            rw [h_ideal_eq_hyp_28]
            exact Ideal.subset_span rfl
          have hmem : c.artinGaloisDef_50 j ∈ Ideal.span ({c'.artinGaloisDef_50 t} : Set Γ(X, U)) := by
            rw [← h_ideal_eq_hyp_28, h_ideal_eq_hyp_50]
            exact Ideal.subset_span rfl
          obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Ideal.mem_span_singleton'.mp hmem
          have h_step_hyp_43102 : D (c.artinGaloisDef_50 j) = c'.artinGaloisDef_50 t * D v := by
            rw [← core_arithmetic_eq_lem_15176, Derivation.leibniz, hD0 t h_ne_hyp_102, smul_zero, zero_add, smul_eq_mul]
          rw [h_step_hyp_43102]
          exact Ideal.mul_mem_right _ _ hct
    have matrix_linear_le_lem_796 : (1 : Γ(X, U)) ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
      have hsum : (1 : Γ(X, U)) = ∑ j ∈ S, (a j * D (c.artinGaloisDef_50 j) + c.artinGaloisDef_50 j * D (a j)) := by
        calc (1 : Γ(X, U)) = D (c'.artinGaloisDef_50 ideal_zmod_eventually_lem) := hD1.symm
          _ = D (∑ j ∈ S, a j * c.artinGaloisDef_50 j) := by rw [ha]
          _ = ∑ j ∈ S, D (a j * c.artinGaloisDef_50 j) := map_sum D (fun j => a j * c.artinGaloisDef_50 j) S
          _ = ∑ j ∈ S, (a j * D (c.artinGaloisDef_50 j) + c.artinGaloisDef_50 j * D (a j)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Derivation.leibniz, smul_eq_mul]
      rw [hsum]
      refine Ideal.sum_mem _ fun j hj => add_mem ?_ ?_
      · by_cases hlj : ∃ i : ℕ, i < N.length ∧ convexMeasureDef_462 i = some j
        · obtain ⟨i, hi, hli⟩ := hlj
          exact Ideal.mul_mem_left _ _ (h_step_hyp_3686 j hj i hi hli)
        · have haj : a j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
            by_contra h_step_hyp_45784
            exact hex ⟨j, hj, h_step_hyp_45784, fun i hi hli => hlj ⟨i, hi, hli⟩⟩
          exact Ideal.mul_mem_right _ _ haj
      · exact Ideal.mul_mem_right _ _ (h_step_hyp_54798 j hj)
    exact (hU.primeIdealOf ⟨x, hx⟩).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr matrix_linear_le_lem_796)

theorem schemes_curves_prop_of_mvpoly_poly_lem_6 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m)
    [Algebra k Γ(X, U)] [Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)]
    [IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)]
    [Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)]
    (h_step_hyp_41638 : algebraMap k Γ(X, U) = schemeDef_282 k p U)
    (hc : algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) = c.idealDef_158)
    (j : Fin m) :
    SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) =
      KaehlerDifferential.D k Γ(X, U) (c.artinGaloisDef_50 j) := by
  rw [SchemesCurvesNs228.schemes_curves_eq_lem_2342, SchemesCurvesNs228.schemes_curves_eq_lem_2450, hc,
    SchemesCurvesNs632.mvpoly_poly_eq_lem_468]

theorem schemes_curves_prop_of_mvpoly_poly_lem_50 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {V : X.Opens}
    (hV : IsAffineOpen V) {m : ℕ}
    (f : MvPolynomial (ULift.{u} (Fin m)) k →+* Γ(X, V))
    (hC : ∀ a : k, f (MvPolynomial.C a) = schemeDef_282 k p V a)
    (hf : @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) _ _
      f.toAlgebra) :
    f.Etale := by
  let h_step_hyp_50792 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := f.toAlgebra
  let h_step_hyp_15118 : Algebra k Γ(X, V) := schemesCurvesDef_540 k p V
  have hk : (algebraMap k Γ(X, V)) = schemeDef_282 k p V :=
    schemes_curves_eq_of_scheme_lem_832 k p V
  have h1 : (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V)) = f := rfl
  have h_step_hyp_8108 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    rw [hk, h1, MvPolynomial.algebraMap_eq, hC]
  have instFT : Algebra.FiniteType k Γ(X, V) := SchemeStruct38 k p ⟨V, hV⟩ hk
  have h_finite_hyp_112 : Algebra.FiniteType (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := by
    obtain ⟨t, ht⟩ := instFT.out
    refine ⟨⟨t, ?_⟩⟩
    rw [Algebra.eq_top_iff]
    intro x
    have hx : x ∈ Algebra.adjoin k (↑t : Set Γ(X, V)) := by
      rw [ht]
      exact Algebra.mem_top
    have hle : Algebra.adjoin k (↑t : Set Γ(X, V)) ≤
        Subalgebra.restrictScalars k
          (Algebra.adjoin (MvPolynomial (ULift.{u} (Fin m)) k) (↑t : Set Γ(X, V))) :=
      Algebra.adjoin_le Algebra.subset_adjoin
    exact hle hx
  have h_step_hyp_12104 : Algebra.FinitePresentation (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := by
    rw [← Algebra.FinitePresentation.of_finiteType]
    exact h_finite_hyp_112
  have h_step_hyp_35400 : @Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) _ _ h_step_hyp_50792 :=
    ⟨hf, h_step_hyp_12104⟩
  exact h_step_hyp_35400

theorem schemes_curves_exists_of_ideal_scheme_lem_14 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {U : X.Opens}
    (hU : IsAffineOpen U) {m : ℕ} (c : SchemesCurvesNs632 p U m) {x : X} (hx : x ∈ U)
    (S : Finset (Fin m)) (a : Fin m → Γ(X, U)) (j : Fin m) (h_mem_hyp_3684 : j ∈ S)
    (hS : ∀ i ∈ S, c.artinGaloisDef_50 i ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal)
    (haj : a j ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (hVU : V ≤ U) (_ : x ∈ V) (c' : SchemesCurvesNs632 p V m),
      (∀ i : Fin m, i ≠ j →
          c'.artinGaloisDef_50 i = (X.presheaf.map (homOfLE hVU).op).hom (c.artinGaloisDef_50 i)) ∧
      c'.artinGaloisDef_50 j = (X.presheaf.map (homOfLE hVU).op).hom (∑ i ∈ S, a i * c.artinGaloisDef_50 i) ∧
      IsUnit ((X.presheaf.map (homOfLE hVU).op).hom (a j)) := by
  classical
  let h_step_hyp_40366 : Algebra k Γ(X, U) := schemesCurvesDef_540 k p U
  let h_step_hyp_59066 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  have h_step_hyp_12762 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.mvpoly_poly_prop_lem
  have h_step_hyp_56046 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.mvpoly_poly_prop_lem_322 hU
  obtain ⟨v, h_eq_zero_hyp_56, h_ne_zero_hyp_1860⟩ : ∃ v : ULift.{u} (Fin m) → Γ(X, U),
      v (ULift.up j) = ∑ i ∈ S, a i * c.artinGaloisDef_50 i ∧
        ∀ i : ULift.{u} (Fin m), i ≠ ULift.up j → v i = c.artinGaloisDef_50 i.down := by
    refine ⟨Function.update (fun i : ULift.{u} (Fin m) => c.artinGaloisDef_50 i.down) (ULift.up j)
      (∑ i ∈ S, a i * c.artinGaloisDef_50 i), ?_, fun i hi => ?_⟩
    · rw [Function.update_apply, if_pos rfl]
    · rw [Function.update_apply, if_neg hi]
  have h_step_hyp_30512 : ∀ i : ULift.{u} (Fin m),
      SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin m)) Γ(X, U) i =
        KaehlerDifferential.D k Γ(X, U) (c.artinGaloisDef_50 i.down) := fun i =>
    schemes_curves_prop_of_mvpoly_poly_lem_6 c (schemes_curves_eq_of_scheme_lem_832 k p U)
      (SchemesCurvesNs632.mvpoly_poly_eq_lem_472 c) i.down
  have sumDef_588 : (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) =
      Function.update (⇑(SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin m)) Γ(X, U)))
        (ULift.up j) (KaehlerDifferential.D k Γ(X, U) (∑ i ∈ S, a i * c.artinGaloisDef_50 i)) := by
    funext i
    by_cases hi : i = ULift.up j
    · rw [Function.update_apply, if_pos hi, hi, h_eq_zero_hyp_56]
    · rw [Function.update_apply, if_neg hi, h_ne_zero_hyp_1860 i hi, h_step_hyp_30512 i]
  have h_det_hyp_2 : (SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin m)) Γ(X, U)).det
        (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) =
      SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
        (∑ i ∈ S, a i * c.artinGaloisDef_50 i) := by
    rw [sumDef_588, det_eq_lem_138, SchemesCurvesNs228.schemes_curves_eq_lem_1416]
  have h_step_hyp_42 : SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
      (c.artinGaloisDef_50 j) = 1 := by
    rw [← c.schemes_curves_eq_lem_2532 j]
    exact SchemesCurvesNs228.schemes_curves_eq_lem_2056 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
  have h_finrank_ne_zero_hyp_2 : ∀ i : Fin m, i ≠ j →
      SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
        (c.artinGaloisDef_50 i) = 0 := by
    intro i hi
    rw [← c.schemes_curves_eq_lem_2532 i]
    exact SchemesCurvesNs228.schemes_curves_eq_zero_lem_90 k (ULift.{u} (Fin m)) Γ(X, U)
      (ULift.up j) (ULift.up i) (fun h => hi (congrArg ULift.down h).symm)
  have h_sum_mem_hyp_84 : SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
        (∑ i ∈ S, a i * c.artinGaloisDef_50 i) =
      a j + ∑ i ∈ S, c.artinGaloisDef_50 i *
        SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) (a i) := by
    have h3 : ∀ i ∈ S, i ≠ j →
        a i * SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
          (c.artinGaloisDef_50 i) = 0 := by
      intro i _ hij
      rw [h_finrank_ne_zero_hyp_2 i hij, mul_zero]
    have h1 : SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
          (∑ i ∈ S, a i * c.artinGaloisDef_50 i) =
        (∑ i ∈ S, a i * SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin m)) Γ(X, U)
          (ULift.up j) (c.artinGaloisDef_50 i)) +
          ∑ i ∈ S, c.artinGaloisDef_50 i * SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin m)) Γ(X, U)
            (ULift.up j) (a i) := by
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Derivation.leibniz, smul_eq_mul]
    rw [h1, Finset.sum_eq_single_of_mem j h_mem_hyp_3684 h3, h_step_hyp_42, mul_one]
  have h_step_hyp_58096 : (SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin m)) Γ(X, U)).det
      (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) ∉
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [h_det_hyp_2]
    intro hmem
    refine haj ?_
    have hrw : a j =
        SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
          (∑ i ∈ S, a i * c.artinGaloisDef_50 i) -
          ∑ i ∈ S, c.artinGaloisDef_50 i * SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin m)) Γ(X, U)
            (ULift.up j) (a i) := by
      rw [h_sum_mem_hyp_84]; ring
    rw [hrw]
    exact Submodule.sub_mem _ hmem
      (Ideal.sum_mem _ fun i hi => Ideal.mul_mem_right _ _ (hS i hi))
  obtain ⟨g, h_step_hyp_50890⟩ : ∃ g : Γ(X, U), g =
      (SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin m)) Γ(X, U)).det
        (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) * a j := ⟨_, rfl⟩
  have h_step_hyp_13988 : g ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [h_step_hyp_50890]
    intro hmem
    rcases (hU.primeIdealOf ⟨x, hx⟩).isPrime.mem_or_mem hmem with h | h
    · exact h_step_hyp_58096 h
    · exact haj h
  have h_step_hyp_28078 : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have hVU : X.basicOpen g ≤ U := X.basicOpen_le g
  have hxV : x ∈ X.basicOpen g := schemes_curves_mem_of_ideal_scheme_lem_30 hU hx g h_step_hyp_13988
  let h_step_hyp_30782 : Algebra k Γ(X, X.basicOpen g) := schemesCurvesDef_540 k p (X.basicOpen g)
  have h_step_hyp_54910 : IsLocalization (Submonoid.powers g) Γ(X, X.basicOpen g) :=
    hU.isLocalization_basicOpen g
  have h_step_hyp_9496 : IsScalarTower k Γ(X, U) Γ(X, X.basicOpen g) :=
    schemes_curves_prop_lem_1158 k p U g (schemes_curves_eq_of_scheme_lem_832 k p U)
      (schemes_curves_eq_of_scheme_lem_832 k p (X.basicOpen g)) rfl
  have h_step_hyp_54918 : IsUnit (algebraMap Γ(X, U) Γ(X, X.basicOpen g) g) :=
    IsLocalization.map_units (M := Submonoid.powers g) Γ(X, X.basicOpen g)
      ⟨g, Submonoid.mem_powers g⟩
  have hmul : algebraMap Γ(X, U) Γ(X, X.basicOpen g) g =
      algebraMap Γ(X, U) Γ(X, X.basicOpen g)
        ((SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin m)) Γ(X, U)).det
          (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i))) *
        algebraMap Γ(X, U) Γ(X, X.basicOpen g) (a j) := by
    rw [← map_mul, ← h_step_hyp_50890]
  rw [hmul] at h_step_hyp_54918
  have h_eq_hyp_2582 := isUnit_of_mul_isUnit_left h_step_hyp_54918
  have h_eq_hyp_2154 := isUnit_of_mul_isUnit_right h_step_hyp_54918
  obtain ⟨e, he⟩ := schemes_curves_prop_of_mvpoly_poly_lem_100 (Submonoid.powers g) v h_eq_hyp_2582
  obtain ⟨w, hw⟩ : ∃ w : ULift.{u} (Fin m) → Γ(X, X.basicOpen g),
      ∀ i : ULift.{u} (Fin m), w i = algebraMap Γ(X, U) Γ(X, X.basicOpen g) (v i) :=
    ⟨_, fun _ => rfl⟩
  have matrix_linear_eq_zero_lem_1192 : IsUnit (e.det fun i : ULift.{u} (Fin m) =>
      KaehlerDifferential.D k Γ(X, X.basicOpen g) (w i)) := by
    have h_eq_hyp_9734 : (fun i : ULift.{u} (Fin m) =>
        KaehlerDifferential.D k Γ(X, X.basicOpen g) (w i)) =
        fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, X.basicOpen g)
          (algebraMap Γ(X, U) Γ(X, X.basicOpen g) (v i)) := by
      funext i
      rw [hw i]
    rw [h_eq_hyp_9734]
    exact he
  have h_step_hyp_46792 : Algebra.FormallySmooth k Γ(X, X.basicOpen g) :=
    schemes_curves_prop_of_scheme_lem_160 k p (X.basicOpen g) h_step_hyp_28078
      (schemes_curves_eq_of_scheme_lem_832 k p (X.basicOpen g))
  have hFE := SchemesCurvesNs228.mvpoly_poly_prop_of_det_lem_2 e w matrix_linear_eq_zero_lem_1192
  have hC : ∀ b : k,
      ((MvPolynomial.aeval w :
          MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom)
        (MvPolynomial.C b) = schemeDef_282 k p (X.basicOpen g) b := by
    intro b
    have h1 : (MvPolynomial.aeval w :
        MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)) (MvPolynomial.C b) =
        algebraMap k Γ(X, X.basicOpen g) b := MvPolynomial.aeval_C w b
    exact h1.trans (DFunLike.congr_fun (schemes_curves_eq_of_scheme_lem_832 k p (X.basicOpen g)) b)
  have h_step_hyp_14060 : ∀ i : ULift.{u} (Fin m),
      ((MvPolynomial.aeval w :
          MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom)
        (MvPolynomial.X i) = w i := fun i => MvPolynomial.aeval_X w i
  have h_step_hyp_29918 : ((MvPolynomial.aeval w :
      MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom).Etale :=
    schemes_curves_prop_of_mvpoly_poly_lem_50 p h_step_hyp_28078
      ((MvPolynomial.aeval w :
        MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom) hC hFE
  obtain ⟨c', hc'⟩ := schemes_curves_eq_of_mvpoly_poly_lem_46 p h_step_hyp_28078 w
    ((MvPolynomial.aeval w :
      MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom)
    hC h_step_hyp_14060 h_step_hyp_29918
  refine ⟨X.basicOpen g, h_step_hyp_28078, hVU, hxV, c', ?_, ?_, h_eq_hyp_2154⟩
  · intro i hi
    exact ((hc' i).trans (hw (ULift.up i))).trans
      (congrArg (algebraMap Γ(X, U) Γ(X, X.basicOpen g))
        (h_ne_zero_hyp_1860 (ULift.up i) (fun h => hi (congrArg ULift.down h))))
  · exact ((hc' j).trans (hw (ULift.up j))).trans
      (congrArg (algebraMap Γ(X, U) Γ(X, X.basicOpen g)) h_eq_zero_hyp_56)

theorem schemes_curves_prop_of_ideal_scheme_lem_568 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z H : X.IdealSheafData)
    (N : List X.IdealSheafData) (hN : SchemesCurvesNs108 p (H :: N)) (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z N)
    (h_mem_hyp_2262 : H ≤ Z) : SchemesCurvesBaseNs2 p Z (H :: N) := by
  refine schemes_curves_prop_of_ideal_supp_lem_106 ?_
  intro x hx
  obtain ⟨U, hU, hxU, m, c, convexMeasureDef_462, S, m', c', ideal_zmod_eventually_lem, IsCombinatoricsGraphLtPred34, hZU, h_le_hyp_1604, val_fld_5684, h_step_hyp_59350, h_step_hyp_11432, hj0⟩ :=
    schemes_curves_exists_of_ideal_supp_lem p Z H N hN IsConvexMeasureExistsPred82 h_mem_hyp_2262 x hx
  obtain ⟨a, ha, j, h_mem_hyp_3684, h_step_hyp_45784, h_step_hyp_15122⟩ :=
    schemes_curves_prop_of_ideal_supp_lem_18 p hU hxU c convexMeasureDef_462 S c' ideal_zmod_eventually_lem IsCombinatoricsGraphLtPred34 Z H N hx val_fld_5684 hZU h_le_hyp_1604 h_step_hyp_11432 hj0 h_mem_hyp_2262
  have h_step_hyp_44170 : Z.ideal ⟨U, hU⟩ = Ideal.span (c.artinGaloisDef_50 '' (S : Set (Fin m))) :=
    c.ideal_eq_lem_158 hU Z S hZU
  have h_step_hyp_16036 : H.ideal ⟨U, hU⟩ = Ideal.span ({c'.artinGaloisDef_50 ideal_zmod_eventually_lem} : Set Γ(X, U)) :=
    ideal_eq_of_scheme_lem_16 hU c' H ideal_zmod_eventually_lem h_le_hyp_1604
  have h_step_hyp_54798 : ∀ i ∈ S, c.artinGaloisDef_50 i ∈ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal := by
    intro i hi
    refine ideal_le_of_supp_lem Z hU hxU hx ?_
    rw [h_step_hyp_44170]
    exact Ideal.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩
  obtain ⟨V, hV, hVU, hxV, c2, h_step_hyp_56178, h_step_hyp_47208, h_step_hyp_21288⟩ :=
    schemes_curves_exists_of_ideal_scheme_lem_14 p hU c hxU S a j h_mem_hyp_3684 h_step_hyp_54798 h_step_hyp_45784
  have h_step_hyp_21906 : c2.artinGaloisDef_50 = Function.update
      (fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (c.artinGaloisDef_50 i)) j
      (∑ i ∈ S, (X.presheaf.map (homOfLE hVU).op).hom (a i) *
        (X.presheaf.map (homOfLE hVU).op).hom (c.artinGaloisDef_50 i)) := by
    funext i
    by_cases hij : i = j
    · rw [Function.update_apply, if_pos hij, hij, h_step_hyp_47208, map_sum]
      exact Finset.sum_congr rfl fun t _ => map_mul _ _ _
    · rw [Function.update_apply, if_neg hij]
      exact h_step_hyp_56178 i hij
  have h_det_eq_hyp_6 : Ideal.span (c2.artinGaloisDef_50 '' (S : Set (Fin m)))
      = Ideal.span ((fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (c.artinGaloisDef_50 i)) ''
        (S : Set (Fin m))) := by
    rw [h_step_hyp_21906]
    exact ideal_sum_mem_lem
      (fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (c.artinGaloisDef_50 i)) S
      (fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (a i)) j h_mem_hyp_3684 h_step_hyp_21288
  have h_step_hyp_26460 : Z.ideal ⟨V, hV⟩ = Ideal.span (c2.artinGaloisDef_50 '' (S : Set (Fin m))) := by
    rw [h_det_eq_hyp_6, ideal_eq_of_scheme_lem_54 Z hU hV hVU (c.artinGaloisDef_50 '' (S : Set (Fin m))) h_step_hyp_44170,
      Set.image_image]
  have h_step_hyp_54074 : idealSchemeIdealDef_4 Z V = c2.mvpolyPolyIdealDef_54 S :=
    schemes_curves_eq_of_ideal_scheme_lem_210 hV c2 Z S h_step_hyp_26460
  have h_step_hyp_47158 : H.ideal ⟨V, hV⟩
      = Ideal.span (c2.artinGaloisDef_50 '' ((({j} : Finset (Fin m))) : Set (Fin m))) := by
    rw [Finset.coe_singleton, Set.image_singleton,
      ideal_eq_of_scheme_lem_54 H hU hV hVU ({c'.artinGaloisDef_50 ideal_zmod_eventually_lem} : Set Γ(X, U)) h_step_hyp_16036,
      Set.image_singleton, ha, ← h_step_hyp_47208]
  have h_step_hyp_27388 : idealSchemeIdealDef_4 H V = c2.mvpolyPolyIdealDef_54 {j} :=
    schemes_curves_eq_of_ideal_scheme_lem_210 hV c2 H {j} h_step_hyp_47158
  have h_step_hyp_30790 : ∀ (i : ℕ) (hi : i < N.length) (t : Fin m), convexMeasureDef_462 i = some t →
      idealSchemeIdealDef_4 (N[i]'hi) V = c2.mvpolyPolyIdealDef_54 {t} := by
    intro i hi t hlt
    have matrix_linear_eq_lem_4026 : t ≠ j := by
      intro hcon
      exact h_step_hyp_15122 i hi (by rw [hlt, hcon])
    have h_eq_hyp_3798 : idealSchemeIdealDef_4 (N[i]'hi) U = c.mvpolyPolyIdealDef_54 {t} := (val_fld_5684 i hi).2 t hlt
    have h_ideal_norm_ideal_le_hyp_10 : (N[i]'hi).ideal ⟨U, hU⟩ = Ideal.span ({c.artinGaloisDef_50 t} : Set Γ(X, U)) :=
      ideal_eq_of_scheme_lem_16 hU c (N[i]'hi) t h_eq_hyp_3798
    have h_step_hyp_40112 : (N[i]'hi).ideal ⟨V, hV⟩
        = Ideal.span (c2.artinGaloisDef_50 '' ((({t} : Finset (Fin m))) : Set (Fin m))) := by
      rw [Finset.coe_singleton, Set.image_singleton, h_step_hyp_56178 t matrix_linear_eq_lem_4026,
        ideal_eq_of_scheme_lem_54 (N[i]'hi) hU hV hVU ({c.artinGaloisDef_50 t} : Set Γ(X, U)) h_ideal_norm_ideal_le_hyp_10,
        Set.image_singleton]
    exact schemes_curves_eq_of_ideal_scheme_lem_210 hV c2 (N[i]'hi) {t} h_step_hyp_40112
  have h_step_hyp_14112 : ∀ (i : ℕ) (hi : i < N.length), convexMeasureDef_462 i = none →
      idealSchemeIdealDef_4 (N[i]'hi) V = ⊤ := by
    intro i hi hn
    exact schemes_curves_eq_of_ideal_scheme_lem_806 (N[i]'hi) hVU ((val_fld_5684 i hi).1 hn)
  obtain ⟨h_step_hyp_51186, h_le_hyp_15378, h_step_hyp_17948⟩ :
      ∃ matrixLinearDef_216 : ℕ → Option (Fin m), matrixLinearDef_216 0 = some j ∧ ∀ i : ℕ, matrixLinearDef_216 (i + 1) = convexMeasureDef_462 i :=
    ⟨fun i => if i = 0 then some j else convexMeasureDef_462 (i - 1), by simp, fun i => by simp⟩
  refine ⟨V, hxV, m, c2, h_step_hyp_51186, S, ?_, ?_, ?_, h_step_hyp_54074⟩
  · intro i hi i' hi' t h1 h2
    rcases i with _ | core_arithmetic_le_lem_4728
    · rcases i' with _ | h_eq_hyp_3084
      · rfl
      · exfalso
        rw [h_le_hyp_15378] at h1
        rw [h_step_hyp_17948 h_eq_hyp_3084] at h2
        have hb : h_eq_hyp_3084 < N.length := by
          simp only [List.length_cons] at hi'
          omega
        exact h_step_hyp_15122 h_eq_hyp_3084 hb (h2.trans h1.symm)
    · rcases i' with _ | h_eq_hyp_3084
      · exfalso
        rw [h_le_hyp_15378] at h2
        rw [h_step_hyp_17948 core_arithmetic_le_lem_4728] at h1
        have hb : core_arithmetic_le_lem_4728 < N.length := by
          simp only [List.length_cons] at hi
          omega
        exact h_step_hyp_15122 core_arithmetic_le_lem_4728 hb (h1.trans h2.symm)
      · rw [h_step_hyp_17948 core_arithmetic_le_lem_4728] at h1
        rw [h_step_hyp_17948 h_eq_hyp_3084] at h2
        have hb1 : core_arithmetic_le_lem_4728 < N.length := by
          simp only [List.length_cons] at hi
          omega
        have hb2 : h_eq_hyp_3084 < N.length := by
          simp only [List.length_cons] at hi'
          omega
        have hee := h_step_hyp_59350 core_arithmetic_le_lem_4728 h_eq_hyp_3084 hb1 hb2 t h1 h2
        omega
  · intro i hi hn
    rcases i with _ | core_arithmetic_le_lem_4728
    · rw [h_le_hyp_15378] at hn
      exact absurd hn (Option.some_ne_none j)
    · rw [h_step_hyp_17948 core_arithmetic_le_lem_4728] at hn
      have hb : core_arithmetic_le_lem_4728 < N.length := by
        simp only [List.length_cons] at hi
        omega
      exact h_step_hyp_14112 core_arithmetic_le_lem_4728 hb hn
  · intro i hi t hs
    rcases i with _ | core_arithmetic_le_lem_4728
    · rw [h_le_hyp_15378] at hs
      have matrix_linear_eq_lem_4026 : t = j := (Option.some.inj hs).symm
      subst matrix_linear_eq_lem_4026
      exact h_step_hyp_27388
    · rw [h_step_hyp_17948 core_arithmetic_le_lem_4728] at hs
      have hb : core_arithmetic_le_lem_4728 < N.length := by
        simp only [List.length_cons] at hi
        omega
      exact h_step_hyp_30790 core_arithmetic_le_lem_4728 hb t hs

end SchemesCurvesNs936
