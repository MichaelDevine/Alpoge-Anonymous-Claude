import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs368IdealScheme98

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936.SchemesCurvesNs368

private theorem schemes_curves_mem_of_scheme_lem_12 (X : Scheme.{u}) (x : ↥X) :
    ∃ U : X.affineOpens, x ∈ U.1.1 := by
  have hx : x ∈ (⨆ U : X.affineOpens, (U : X.Opens)) := by
    rw [AlgebraicGeometry.iSup_affineOpens_eq_top X]
    trivial
  obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨U, hU⟩

theorem ideal_ne_of_scheme_lem
    (X : Scheme.{u}) (x y : ↥X) (h : y ⤳ x) (coeff_ne_zero_of_val_lem : y ≠ x) :
    IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ≠ ⊥ := by
  intro hbot
  obtain ⟨U, h_mem_hyp_3344⟩ := schemes_curves_mem_of_scheme_lem_12 X x
  have hxU : x ∈ U.1 := h_mem_hyp_3344
  have hU : IsAffineOpen U.1 := U.2
  have hmem : x ∈ closure ({y} : Set ↥X) := specializes_iff_mem_closure.mp h
  have hyU : y ∈ U.1 := by
    have hopen : IsOpen ((U.1 : Set ↥X)) := U.1.2
    obtain ⟨z, h_mem_hyp_1992, hzy⟩ := (mem_closure_iff.mp hmem) ((U.1 : Set ↥X)) hopen hxU
    rw [Set.mem_singleton_iff] at hzy
    have hy2 : y ∈ ((U.1 : Set ↥X)) := by rw [← hzy]; exact h_mem_hyp_1992
    exact hy2
  have hind : Topology.IsInducing (⇑(hU.fromSpec)) :=
    (hU.fromSpec).isOpenEmbedding.toIsEmbedding.toIsInducing
  have e1 : (⇑(hU.fromSpec)) (hU.primeIdealOf ⟨x, hxU⟩) = x :=
    hU.fromSpec_primeIdealOf ⟨x, hxU⟩
  have e2 : (⇑(hU.fromSpec)) (hU.primeIdealOf ⟨y, hyU⟩) = y :=
    hU.fromSpec_primeIdealOf ⟨y, hyU⟩
  have hspec : hU.primeIdealOf ⟨y, hyU⟩ ⤳ hU.primeIdealOf ⟨x, hxU⟩ := by
    apply hind.specializes_iff.mp
    rw [e1, e2]
    exact h
  have hqp : (hU.primeIdealOf ⟨y, hyU⟩).asIdeal ≤ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal := by
    have h2 := specializes_iff_mem_closure.mp hspec
    rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus] at h2
    exact fun z hz => h2 hz
  have hne' : (hU.primeIdealOf ⟨y, hyU⟩).asIdeal ≠ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal := by
    intro heq
    apply coeff_ne_zero_of_val_lem
    have hpe : hU.primeIdealOf ⟨y, hyU⟩ = hU.primeIdealOf ⟨x, hxU⟩ := PrimeSpectrum.ext heq
    exact e2.symm.trans (by rw [hpe]; exact e1)
  obtain ⟨a, hap, haq⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hqp hne')
  let _ : Algebra Γ(X, U.1) ↑(X.presheaf.stalk x) := (X.presheaf.germ U.1 x hxU).hom.toAlgebra
  have hloc : IsLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      ↑(X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hxU⟩
  have hmax : Ideal.map (algebraMap Γ(X, U.1) ↑(X.presheaf.stalk x))
      (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
      = IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) :=
    IsLocalization.AtPrime.map_eq_maximalIdeal ..
  have h_step_hyp_55578 : (algebraMap Γ(X, U.1) ↑(X.presheaf.stalk x)) a
      ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
    rw [← hmax]
    exact Ideal.mem_map_of_mem _ hap
  have h0 : (algebraMap Γ(X, U.1) ↑(X.presheaf.stalk x)) a = 0 := by
    rw [hbot] at h_step_hyp_55578
    simpa using h_step_hyp_55578
  have h1 : (algebraMap Γ(X, U.1) ↑(X.presheaf.stalk x)) a
      = (algebraMap Γ(X, U.1) ↑(X.presheaf.stalk x)) 0 := by
    rw [h0, map_zero]
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists
    (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl ↑(X.presheaf.stalk x)).mp h1
  have hca : (c : Γ(X, U.1)) * a = 0 := by
    rw [mul_zero] at hc
    exact hc
  have hcp : (c : Γ(X, U.1)) ∉ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal := c.2
  have h_le_hyp_2628 : (c : Γ(X, U.1)) ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := fun hc0 => hcp (hqp hc0)
  have h_step_hyp_62996 : (c : Γ(X, U.1)) * a ∈ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    rw [hca]
    exact Submodule.zero_mem _
  rcases (hU.primeIdealOf ⟨y, hyU⟩).isPrime.mem_or_mem h_step_hyp_62996 with hcc | prop_fld_1970
  · exact h_le_hyp_2628 hcc
  · exact haq prop_fld_1970

theorem ideal_scheme_eq_of_irred_lem_2
    (X : Scheme.{u}) (S : Closeds ↥X) (x : ↥X)
    (hx : IsGenericPoint x (S : Set ↥X)) :
    SchemesCurvesNs936.IsIdealPrimeAbsExistsPred4 (Scheme.IdealSheafData.vanishingIdeal S) x
      = IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
  have hx' : closure ({x} : Set ↥X) = (S : Set ↥X) := hx
  have h_irred_hyp_70 : IsIrreducible (S : Set ↥X) := by
    rw [← hx']
    exact isIrreducible_singleton.closure
  have hMax : Maximal (fun s : Set ↥X => IsIrreducible s ∧ s ⊆ (S : Set ↥X)) (S : Set ↥X) := by
    constructor
    · exact ⟨h_irred_hyp_70, subset_rfl⟩
    · intro b hb _
      exact hb.2
  exact _root_.SchemesCurvesNs936.ideal_scheme_eq_of_irred_lem_2 S x (S : Set ↥X) hMax hx

theorem ideal_scheme_eq_lem_26
    (X : Scheme.{u}) [IsLocallyNoetherian X] (S : Closeds ↥X) (x : ↥X)
    (hx : IsGenericPoint x (S : Set ↥X))
    (hS : (S : Set ↥X) ∉ irreducibleComponents ↥X) :
    SchemesCurvesNs936.idealIdealDef_62 (Scheme.IdealSheafData.vanishingIdeal S) x = 1 := by
  have hx' : closure ({x} : Set ↥X) = (S : Set ↥X) := hx
  have h_irred_hyp_70 : IsIrreducible (S : Set ↥X) := by
    rw [← hx']
    exact isIrreducible_singleton.closure
  have hxS : x ∈ (S : Set ↥X) := by
    rw [← hx']
    exact subset_closure (Set.mem_singleton x)
  have hMax : Maximal (fun s : Set ↥X => IsIrreducible s ∧ s ⊆ (S : Set ↥X)) (S : Set ↥X) := by
    constructor
    · exact ⟨h_irred_hyp_70, subset_rfl⟩
    · intro b hb _
      exact hb.2
  obtain ⟨t, h_step_hyp_11134, hSt, h_step_hyp_57618⟩ := exists_preirreducible (S : Set ↥X) h_irred_hyp_70.2
  have h_irred_hyp_40 : IsIrreducible t := ⟨⟨x, hSt hxS⟩, h_step_hyp_11134⟩
  have h_closed_hyp_60 : IsClosed t := by
    have h1 : closure t = t := h_step_hyp_57618 (closure t) h_step_hyp_11134.closure subset_closure
    rw [← h1]
    exact isClosed_closure
  have h_step_hyp_22414 : t ∈ irreducibleComponents ↥X := by
    constructor
    · exact h_irred_hyp_40
    · intro u hu htu
      exact (h_step_hyp_57618 u hu.2 htu).le
  have h_ne_hyp_408 : (S : Set ↥X) ≠ t := by
    intro h_zmod_eq_hyp_14
    exact hS (h_zmod_eq_hyp_14 ▸ h_step_hyp_22414)
  obtain ⟨y, hy⟩ := QuasiSober.sober h_irred_hyp_40 h_closed_hyp_60
  have hy' : closure ({y} : Set ↥X) = t := hy
  have hyx : y ⤳ x := by
    rw [specializes_iff_mem_closure, hy']
    exact hSt hxS
  have h_ne_zero_hyp_1830 : y ≠ x := by
    intro h_zmod_eq_hyp_14
    apply h_ne_hyp_408
    rw [← hx', ← h_zmod_eq_hyp_14]
    exact hy'
  have hbot : IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ≠ ⊥ :=
    ideal_ne_of_scheme_lem X x y hyx h_ne_zero_hyp_1830
  exact _root_.SchemesCurvesNs936.ideal_scheme_eq_of_irred_lem S x (S : Set ↥X) hMax hx hbot

theorem schemes_curves_prop_of_ideal_scheme_lem_392
    (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (U : W.Opens) (D : (U.toScheme).IdealSheafData)
    (hD : IsIdealSchemePropPred2 (U.ι ≫ p) D) :
    IsLocallyNoetherian D.subscheme := by
  obtain ⟨_, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := hD
  have : AlgebraicGeometry.Smooth (D.subschemeι ≫ U.ι ≫ p) := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have : LocallyOfFiniteType (D.subschemeι ≫ U.ι ≫ p) := inferInstance
  have : IsNoetherianRing (CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  exact AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian (D.subschemeι ≫ U.ι ≫ p)

theorem schemes_curves_eq_lem_2258 : IdealSchemeStruct54.{u} := by
  intro k hk W p U D hD T y hy hT
  have : IsLocallyNoetherian D.subscheme :=
    schemes_curves_prop_of_ideal_scheme_lem_392 k W p U D hD
  rw [ideal_scheme_eq_lem_12]
  exact ideal_scheme_eq_lem_26 D.subscheme T y hy hT

end SchemesCurvesNs936.SchemesCurvesNs368
