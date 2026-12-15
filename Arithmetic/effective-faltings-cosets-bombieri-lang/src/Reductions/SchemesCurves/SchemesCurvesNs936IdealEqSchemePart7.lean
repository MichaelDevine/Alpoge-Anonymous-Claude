import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart29
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyStruct218
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem ideal_eq_of_scheme_lem_104 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (s : Set Γ(X, U))
    (hcov : ∀ x : X, x ∈ U → ∃ t ∈ s, x ∈ X.basicOpen t) :
    Ideal.span s = ⊤ := by
  have h_eq_hyp_3798 : (⨆ f : s, X.basicOpen (f : Γ(X, U))) = U := by
    refine le_antisymm (iSup_le fun f => Scheme.basicOpen_le (X := X) (f : Γ(X, U)))
      (SetLike.le_def.mpr ?_)
    intro x hx
    obtain ⟨t, primeSpectrumIdealPrimeDef, hxt⟩ := hcov x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨t, primeSpectrumIdealPrimeDef⟩, hxt⟩
  exact (IsAffineOpen.iSup_basicOpen_eq_self_iff hU).mp h_eq_hyp_3798

private theorem schemes_curves_exists_of_ideal_lem {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (M : Submonoid R) (hlocal : @IsLocalization R _ M S _ g.toAlgebra)
    (b : Ideal R) (f : R) (hf : g f ∈ Ideal.map g b) :
    ∃ t ∈ M, t * f ∈ b := by
  let _ : Algebra R S := g.toAlgebra
  have : IsLocalization M S := hlocal
  have hf' : algebraMap R S f ∈ Ideal.map (algebraMap R S) b := hf
  obtain ⟨⟨y, m⟩, he⟩ := (IsLocalization.mem_map_algebraMap_iff (M := M) (S := S)).mp hf'
  rw [← map_mul] at he
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (M := M) (S := S)).mp he
  refine ⟨(c : R) * (m : R), M.mul_mem c.2 m.2, ?_⟩
  have h3 : (c : R) * (m : R) * f = (c : R) * (y : R) := by rw [← hc]; ring
  rw [h3]
  exact b.mul_mem_left _ y.2

private theorem schemes_curves_prop_lem_1340 {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (M : Submonoid R) (hlocal : @IsLocalization R _ M S _ g.toAlgebra)
    (t : R) (ht : t ∈ M) : IsUnit (g t) := by
  let _ : Algebra R S := g.toAlgebra
  have : IsLocalization M S := hlocal
  have h1 : IsUnit (algebraMap R S t) := IsLocalization.map_units S (⟨t, ht⟩ : M)
  exact h1

private theorem schemes_curves_mem_of_ideal_abs_lem {R : Type*} [CommRing R] (b : Ideal R)
    (f : R) (h : Ideal.span {t : R | t * f ∈ b} = ⊤) : f ∈ b := by
  have hC : ∀ g ∈ Ideal.span {t : R | t * f ∈ b}, g * f ∈ b := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => simp
    | add x y hx hy ihx ihy => simpa [add_mul] using b.add_mem ihx ihy
    | smul a x hx ih => simpa [smul_eq_mul, mul_assoc] using b.mul_mem_left a ih
  have h1 : (1 : R) ∈ Ideal.span {t : R | t * f ∈ b} := by
    rw [h]; exact Submodule.mem_top
  simpa using hC 1 h1

theorem schemes_curves_le_of_ideal_scheme_lem_28 {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I ≤ J ↔ ∀ x : X, IsIdealPrimeAbsExistsPred4 I x ≤ IsIdealPrimeAbsExistsPred4 J x := by
  refine ⟨fun h x => schemes_curves_le_of_ideal_lem_36 h x, fun h => ?_⟩
  rw [Scheme.IdealSheafData.le_def]
  intro U f hf
  have hU : IsAffineOpen U.1 := U.2
  have hlocal : ∀ (x : X) (hx : x ∈ U.1),
      @IsLocalization ↥Γ(X, U.1) _
        (IsAffineOpen.primeIdealOf hU ⟨x, hx⟩).asIdeal.primeCompl
        ↥(X.presheaf.stalk x) _ ((X.presheaf.germ U.1 x hx).hom.toAlgebra) := by
    intro x hx
    exact IsAffineOpen.isLocalization_stalk hU ⟨x, hx⟩
  have h_scheme_hyp_30 : ∀ (x : X) (hx : x ∈ U.1) (t : Γ(X, U.1)),
      IsUnit ((X.presheaf.germ U.1 x hx).hom t) → x ∈ X.basicOpen t := by
    intro x hx t ht
    exact (Scheme.mem_basicOpen X t x hx).mpr ht
  have key : ∀ (x : X) (hx : x ∈ U.1),
      ∃ t : Γ(X, U.1), t * f ∈ J.ideal U ∧ x ∈ X.basicOpen t := by
    intro x hx
    have h_step_hyp_44910 : (X.presheaf.germ U.1 x hx).hom f ∈ IsIdealPrimeAbsExistsPred4 I x := by
      rw [ideal_eq_lem_140 I x U hx]
      exact Ideal.mem_map_of_mem _ hf
    have hmem : (X.presheaf.germ U.1 x hx).hom f ∈
        Ideal.map (X.presheaf.germ U.1 x hx).hom (J.ideal U) := by
      have hh := h x h_step_hyp_44910
      rwa [ideal_eq_lem_140 J x U hx] at hh
    obtain ⟨t, h_le_hyp_4090, htf⟩ := schemes_curves_exists_of_ideal_lem (X.presheaf.germ U.1 x hx).hom
      (IsAffineOpen.primeIdealOf hU ⟨x, hx⟩).asIdeal.primeCompl (hlocal x hx) (J.ideal U) f hmem
    exact ⟨t, htf, h_scheme_hyp_30 x hx t (schemes_curves_prop_lem_1340
      (X.presheaf.germ U.1 x hx).hom _ (hlocal x hx) t h_le_hyp_4090)⟩
  have h_mem_hyp_2074 : Ideal.span {t : Γ(X, U.1) | t * f ∈ J.ideal U} = ⊤ := by
    refine ideal_eq_of_scheme_lem_104 hU {t : Γ(X, U.1) | t * f ∈ J.ideal U}
      (fun x hx => ?_)
    obtain ⟨t, htf, hxt⟩ := key x hx
    exact ⟨t, htf, hxt⟩
  exact schemes_curves_mem_of_ideal_abs_lem (J.ideal U) f h_mem_hyp_2074

theorem supp_prop_of_ideal_scheme_lem_2 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (U : X.Opens) (h : idealSchemeIdealDef_4 Z U = ⊤) (x : X) (hx : x ∈ U) : x ∉ Z.support := by
  intro h_step_hyp_54742
  obtain ⟨y, hy⟩ : x ∈ Set.range (⇑U.ι) := by
    rw [Scheme.Opens.range_ι]
    exact hx
  have h' : Z.comap U.ι = ⊤ := h
  have h2 := Scheme.IdealSheafData.support_comap Z U.ι
  have h3 : (⇑U.ι) y ∈ Z.support := by
    rw [hy]
    exact h_step_hyp_54742
  have h4 : y ∈ (Z.comap U.ι).support := by
    rw [h2]
    exact h3
  rw [h', Scheme.IdealSheafData.support_top] at h4
  exact h4

def idealIrredDef {X : Scheme.{u}} (I : X.IdealSheafData) {C : Set X}
    (hC : IsIrreducible C) : ℕ∞ :=
  idealIdealDef_62 I hC.genericPoint

theorem schemes_curves_eq_of_ideal_irred_lem_4 {X : Scheme.{u}} (I : X.IdealSheafData) {C : Set X}
    (hC : IsIrreducible C) :
    idealIrredDef I hC = idealIdealDef_62 I hC.genericPoint := rfl

theorem closed_prop_of_ideal_irred_lem {X : Scheme.{u}} (D : X.IdealSheafData)
    {C : Set X} (hC : IsIrreducible C) (h_subset_hyp_152 : C ⊆ (D.support : Set X))
    (h_step_hyp_22746 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C) :
    IsClosed C := by
  have hsupp : IsClosed ((D.support : Set X)) := D.support.2
  have hsub : closure C ⊆ (D.support : Set X) := closure_minimal h_subset_hyp_152 hsupp
  have heq : closure C = C := h_step_hyp_22746 (closure C) hC.closure subset_closure hsub
  rw [← heq]
  exact isClosed_closure

variable {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))

theorem ideal_eq_lem_428 {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : SchemesCurvesNs632 p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : idealSchemeIdealDef_4 D V = c.mvpolyPolyIdealDef_54 {j}) (y : X) (hy : y ∈ V) :
    IsIdealPrimeAbsExistsPred4 D y =
      Ideal.span ({(X.presheaf.germ V y hy).hom (c.artinGaloisDef_50 j)} : Set (X.presheaf.stalk y)) := by
  have h1 : IsIdealPrimeAbsExistsPred4 D y = Ideal.map (X.presheaf.germ V y hy).hom (D.ideal ⟨V, hV⟩) :=
    ideal_eq_lem_140 D y ⟨V, hV⟩ hy
  have h2 : D.ideal ⟨V, hV⟩ = Ideal.span (c.artinGaloisDef_50 '' (({j} : Finset (Fin n)) : Set (Fin n))) :=
    SchemesCurvesNs632.ideal_eq_lem_158 c hV D {j} hD
  rw [h1, h2, Ideal.map_span]
  simp

theorem ideal_mem_of_supp_lem_2 {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : SchemesCurvesNs632 p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : idealSchemeIdealDef_4 D V = c.mvpolyPolyIdealDef_54 {j}) (y : X) (hy : y ∈ V) (core_arithmetic_eq_lem_9086 : y ∈ D.support) :
    c.artinGaloisDef_50 j ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal := by
  by_contra hcon
  let _ : Algebra (Γ(X, V)) (X.presheaf.stalk y) :=
    (X.presheaf.germ V y hy).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk y)
      (hV.primeIdealOf ⟨y, hy⟩).asIdeal := hV.isLocalization_stalk ⟨y, hy⟩
  have hunit : IsUnit ((X.presheaf.germ V y hy).hom (c.artinGaloisDef_50 j)) :=
    IsLocalization.map_units (S := X.presheaf.stalk y)
      (M := (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl) ⟨c.artinGaloisDef_50 j, hcon⟩
  refine (supp_iff_of_ideal_lem_14 D y).mp core_arithmetic_eq_lem_9086 ?_
  rw [ideal_eq_lem_428 p hV c j D hD y hy]
  exact Ideal.span_singleton_eq_top.mpr hunit

private theorem ideal_iff_of_scheme_lem_10 {Y : Scheme.{u}} {W : Y.Opens}
    (hW : IsAffineOpen W) (y : Y) (hy : y ∈ W) (f : Γ(Y, W)) :
    IsUnit ((Y.presheaf.germ W y hy).hom f) ↔ f ∉ (hW.primeIdealOf ⟨y, hy⟩).asIdeal := by
  let _ : Algebra (Γ(Y, W)) (Y.presheaf.stalk y) := (Y.presheaf.germ W y hy).hom.toAlgebra
  have : IsLocalization.AtPrime (Y.presheaf.stalk y) (hW.primeIdealOf ⟨y, hy⟩).asIdeal :=
    hW.isLocalization_stalk ⟨y, hy⟩
  constructor
  · intro hu hmem
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (↥(Y.presheaf.stalk y))
      (hW.primeIdealOf ⟨y, hy⟩).asIdeal f).mp hu hmem
  · intro hmem
    exact IsLocalization.map_units (S := Y.presheaf.stalk y)
      (M := (hW.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl) ⟨f, hmem⟩

private theorem ideal_le_of_scheme_lem_6 {Y : Scheme.{u}} {W : Y.Opens}
    (hW : IsAffineOpen W) (a b : Y) (ha : a ∈ W) (hb : b ∈ W) (h : a ⤳ b) :
    (hW.primeIdealOf ⟨a, ha⟩).asIdeal ≤ (hW.primeIdealOf ⟨b, hb⟩).asIdeal := by
  intro f hf
  by_contra hcon
  have hb' : b ∈ Y.basicOpen f :=
    (Scheme.mem_basicOpen Y f b hb).mpr ((ideal_iff_of_scheme_lem_10 hW b hb f).mpr hcon)
  have ha' : a ∈ Y.basicOpen f := h.mem_open (Y.basicOpen f).isOpen hb'
  exact ((ideal_iff_of_scheme_lem_10 hW a ha f).mp
    ((Scheme.mem_basicOpen Y f a ha).mp ha')) hf

private theorem ideal_prime_prop_of_scheme_lem {Y : Scheme.{u}} {K : Type u} [Field K]
    {pr : Y ⟶ Spec (CommRingCat.of K)} {W : Y.Opens} (hW : IsAffineOpen W) {n : ℕ}
    (c : SchemesCurvesNs632 pr W n) (j : Fin n) (y : Y) (hy : y ∈ W)
    (h_step_hyp_46074 : c.artinGaloisDef_50 j ∈ (hW.primeIdealOf ⟨y, hy⟩).asIdeal) :
    (Ideal.span ({(Y.presheaf.germ W y hy).hom (c.artinGaloisDef_50 j)} :
      Set (Y.presheaf.stalk y))).IsPrime := by
  let h_step_hyp_11218 : Algebra (MvPolynomial (ULift.{u} (Fin n)) K) (Γ(Y, W)) := c.algebra
  have h_step_hyp_21506 : Algebra.Etale (MvPolynomial (ULift.{u} (Fin n)) K) (Γ(Y, W)) :=
    c.mvpoly_poly_prop_lem_136 hW
  let h_step_hyp_37966 : Algebra (Γ(Y, W)) (Y.presheaf.stalk y) :=
    (Y.presheaf.germ W y hy).hom.toAlgebra
  have h_ideal_prime_eq_hyp_2 : ((hW.primeIdealOf ⟨y, hy⟩).asIdeal).IsPrime :=
    (hW.primeIdealOf ⟨y, hy⟩).isPrime
  have h_prime_hyp_12 : IsLocalization.AtPrime (Y.presheaf.stalk y)
      (hW.primeIdealOf ⟨y, hy⟩).asIdeal := hW.isLocalization_stalk ⟨y, hy⟩
  have h_step_hyp_15706 : schemesCurvesDef_648 K n (Γ(Y, W)) j = c.artinGaloisDef_50 j := by
    rw [mvpoly_poly_eq_lem_1606]
    exact SchemesCurvesNs632.mvpoly_poly_eq_lem_468 c j
  have h := ideal_prime_prop_lem_4 K n (Γ(Y, W))
    ((hW.primeIdealOf ⟨y, hy⟩).asIdeal) (Y.presheaf.stalk y) j
    (by rw [h_step_hyp_15706]; exact h_step_hyp_46074)
  rw [h_step_hyp_15706] at h
  exact h

theorem ideal_eq_of_prime_lem_30 {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : SchemesCurvesNs632 p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : idealSchemeIdealDef_4 D V = c.mvpolyPolyIdealDef_54 {j}) (x η : X) (hx : x ∈ V) (hη : η ∈ V)
    (hspec : η ⤳ x) (h_step_hyp_56530 : η ∈ D.support)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ P : Ideal Γ(X, V), P.IsPrime → c.artinGaloisDef_50 j ∈ P →
      P ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal → P = (hV.primeIdealOf ⟨η, hη⟩).asIdeal) :
    (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.comap (X.presheaf.germ V x hx).hom
        (Ideal.span ({(X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 j)} :
          Set (X.presheaf.stalk x))) := by
  have h_mem_hyp_372 : c.artinGaloisDef_50 j ∈ (hV.primeIdealOf ⟨η, hη⟩).asIdeal :=
    ideal_mem_of_supp_lem_2 p hV c j D hD η hη h_step_hyp_56530
  have h_step_hyp_56714 : (hV.primeIdealOf ⟨η, hη⟩).asIdeal ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    ideal_le_of_scheme_lem_6 hV η x hη hx hspec
  have mvpoly_poly_submodule_exists_lem_6 : (Ideal.span ({(X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 j)} :
      Set (X.presheaf.stalk x))).IsPrime :=
    ideal_prime_prop_of_scheme_lem hV c j x hx (h_step_hyp_56714 h_mem_hyp_372)
  have hPprime : (Ideal.comap (X.presheaf.germ V x hx).hom
      (Ideal.span ({(X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 j)} :
        Set (X.presheaf.stalk x)))).IsPrime := inferInstance
  have htP : c.artinGaloisDef_50 j ∈ Ideal.comap (X.presheaf.germ V x hx).hom
      (Ideal.span ({(X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 j)} :
        Set (X.presheaf.stalk x))) := by
    rw [Ideal.mem_comap]
    exact Ideal.mem_span_singleton_self _
  have h_ideal_hyp_124 : Ideal.map (X.presheaf.germ V x hx).hom
      (Ideal.span ({c.artinGaloisDef_50 j} : Set Γ(X, V)))
      = Ideal.span ({(X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 j)} :
        Set (X.presheaf.stalk x)) := by
    rw [Ideal.map_span, Set.image_singleton]
  have hloc : @IsLocalization ↥Γ(X, V) _ (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      ↥(X.presheaf.stalk x) _ ((X.presheaf.germ V x hx).hom.toAlgebra) :=
    hV.isLocalization_stalk ⟨x, hx⟩
  have h_abs_le_hyp_186 : Ideal.comap (X.presheaf.germ V x hx).hom
      (Ideal.span ({(X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 j)} :
        Set (X.presheaf.stalk x)))
      ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal := by
    intro a ha
    rw [Ideal.mem_comap, ← h_ideal_hyp_124] at ha
    obtain ⟨s, hs, hsa⟩ := schemes_curves_exists_of_ideal_lem (X.presheaf.germ V x hx).hom
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl hloc
      (Ideal.span ({c.artinGaloisDef_50 j} : Set Γ(X, V))) a ha
    have hs' : s ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := hs
    have hsq : s ∉ (hV.primeIdealOf ⟨η, hη⟩).asIdeal := fun hcon => hs' (h_step_hyp_56714 hcon)
    have hle : Ideal.span ({c.artinGaloisDef_50 j} : Set Γ(X, V)) ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal :=
      (Ideal.span_singleton_le_iff_mem _).mpr h_mem_hyp_372
    exact ((hV.primeIdealOf ⟨η, hη⟩).isPrime.mem_or_mem (hle hsa)).resolve_left hsq
  exact (artin_galois_exists_of_submodule_matrix_lem _ hPprime htP h_abs_le_hyp_186).symm

theorem ideal_eq_of_prime_lem_6 {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : SchemesCurvesNs632 p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : idealSchemeIdealDef_4 D V = c.mvpolyPolyIdealDef_54 {j}) (x η : X) (_hx : x ∈ V) (hη : η ∈ V)
    (h_step_hyp_52310 : η ⤳ x) (h_step_hyp_56530 : η ∈ D.support)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ P : Ideal Γ(X, V), P.IsPrime → c.artinGaloisDef_50 j ∈ P →
      P ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal → P = (hV.primeIdealOf ⟨η, hη⟩).asIdeal) :
    IsIdealPrimeAbsExistsPred4 D η = IsLocalRing.maximalIdeal (X.presheaf.stalk η) := by
  let _ : Algebra (Γ(X, V)) (X.presheaf.stalk η) :=
    (X.presheaf.germ V η hη).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk η)
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal := hV.isLocalization_stalk ⟨η, hη⟩
  have halg : (algebraMap (Γ(X, V)) (X.presheaf.stalk η)) = (X.presheaf.germ V η hη).hom := rfl
  have mvpoly_poly_submodule_exists_lem_6 : IsIdealPrimeAbsExistsPred4 D η =
      Ideal.span ({(X.presheaf.germ V η hη).hom (c.artinGaloisDef_50 j)} : Set (X.presheaf.stalk η)) :=
    ideal_eq_lem_428 p hV c j D hD η hη
  have h_eq_hyp_1596 : (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.comap (X.presheaf.germ V η hη).hom
        (Ideal.span ({(X.presheaf.germ V η hη).hom (c.artinGaloisDef_50 j)} :
          Set (X.presheaf.stalk η))) :=
    ideal_eq_of_prime_lem_30 p hV c j D hD η η hη hη specializes_rfl h_step_hyp_56530 artin_galois_exists_of_submodule_matrix_lem
  have coeff_ne_zero_of_val_lem : IsIdealPrimeAbsExistsPred4 D η ≠ ⊤ := (supp_iff_of_ideal_lem_14 D η).mp h_step_hyp_56530
  have hsub : Ideal.comap (X.presheaf.germ V η hη).hom
      (IsLocalRing.maximalIdeal (X.presheaf.stalk η)) ≤
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal := by
    intro a ha
    by_contra hcon
    have hunit : IsUnit ((X.presheaf.germ V η hη).hom a) :=
      IsLocalization.map_units (S := X.presheaf.stalk η)
        (M := (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl) ⟨a, hcon⟩
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha
    exact ha hunit
  have h1 : Ideal.map (algebraMap (Γ(X, V)) (X.presheaf.stalk η))
      (Ideal.comap (algebraMap (Γ(X, V)) (X.presheaf.stalk η))
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η)))
      = IsLocalRing.maximalIdeal (X.presheaf.stalk η) :=
    IsLocalization.map_under (M := (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl)
      (S := X.presheaf.stalk η) _
  refine le_antisymm (IsLocalRing.le_maximalIdeal coeff_ne_zero_of_val_lem) ?_
  rw [mvpoly_poly_submodule_exists_lem_6, ← h1, Ideal.map_le_iff_le_comap, halg]
  exact le_trans hsub (le_of_eq h_eq_hyp_1596)

private theorem ideal_mem_of_prime_lem_20 {A : Type*} [CommRing A] (τ : A)
    (hprime : (Ideal.span ({τ} : Set A)).IsPrime) (hnzd : τ ∈ nonZeroDivisors A) (a : ℕ) :
    ∀ s f : A, s ∉ Ideal.span ({τ} : Set A) →
      s * f ∈ Ideal.span ({τ ^ a} : Set A) → f ∈ Ideal.span ({τ ^ a} : Set A) := by
  induction a with
  | zero =>
      intro s f _ _
      rw [pow_zero, Ideal.span_singleton_one]
      exact Submodule.mem_top
  | succ b ih =>
      intro s f hs polynomial_rings_eq_of_mvpoly_poly_lem_1140
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp polynomial_rings_eq_of_mvpoly_poly_lem_1140
      have h_ideal_mem_hyp_16 : s * f ∈ Ideal.span ({τ} : Set A) := by
        refine Ideal.mem_span_singleton.mpr ⟨τ ^ b * d, ?_⟩
        rw [hd]
        ring
      have hf1 : f ∈ Ideal.span ({τ} : Set A) := (hprime.mem_or_mem h_ideal_mem_hyp_16).resolve_left hs
      obtain ⟨f', rfl⟩ := Ideal.mem_span_singleton.mp hf1
      have h_step_hyp_41612 : (s * f' - τ ^ b * d) * τ = 0 := by
        have h2 : (s * f' - τ ^ b * d) * τ = s * (τ * f') - τ ^ (b + 1) * d := by ring
        rw [h2, hd, sub_self]
      have hsf' : s * f' = τ ^ b * d :=
        eq_of_sub_eq_zero ((mem_nonZeroDivisors_iff.mp hnzd).2 _ h_step_hyp_41612)
      have hf' : f' ∈ Ideal.span ({τ ^ b} : Set A) :=
        ih s f' hs (Ideal.mem_span_singleton.mpr ⟨d, hsf'⟩)
      obtain ⟨e, he⟩ := Ideal.mem_span_singleton.mp hf'
      refine Ideal.mem_span_singleton.mpr ⟨e, ?_⟩
      rw [he]
      ring

theorem schemes_curves_le_of_ideal_prime_lem {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : SchemesCurvesNs632 p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : idealSchemeIdealDef_4 D V = c.mvpolyPolyIdealDef_54 {j}) (x η : X) (hx : x ∈ V) (hη : η ∈ V)
    (hspec : η ⤳ x) (h_step_hyp_56530 : η ∈ D.support)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ P : Ideal Γ(X, V), P.IsPrime → c.artinGaloisDef_50 j ∈ P →
      P ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal → P = (hV.primeIdealOf ⟨η, hη⟩).asIdeal)
    (I : X.IdealSheafData) (a : ℕ) (ha : (a : ℕ∞) ≤ idealIdealDef_62 I η) :
    IsIdealPrimeAbsExistsPred4 I x ≤ IsIdealPrimeAbsExistsPred4 D x ^ a := by
  let _ : Algebra (Γ(X, V)) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hx⟩
  let _ : Algebra (Γ(X, V)) (X.presheaf.stalk η) := (X.presheaf.germ V η hη).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk η) (hV.primeIdealOf ⟨η, hη⟩).asIdeal :=
    hV.isLocalization_stalk ⟨η, hη⟩
  have h_eq_hyp_7392 : (algebraMap (Γ(X, V)) (X.presheaf.stalk η)) = (X.presheaf.germ V η hη).hom := rfl
  have h_ideal_eq_hyp_52 : (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.comap (X.presheaf.germ V x hx).hom
        (Ideal.span ({(X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 j)} : Set (X.presheaf.stalk x))) :=
    ideal_eq_of_prime_lem_30 p hV c j D hD x η hx hη hspec h_step_hyp_56530 artin_galois_exists_of_submodule_matrix_lem
  have h_step_hyp_56714 : ∀ z : Γ(X, V), (X.presheaf.germ V x hx).hom z ∈
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 j)} : Set (X.presheaf.stalk x)) →
      z ∈ (hV.primeIdealOf ⟨η, hη⟩).asIdeal := by
    intro z hz
    rw [h_ideal_eq_hyp_52]
    exact hz
  have h_ideal_hyp_26 : (Ideal.span ({(X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 j)} :
      Set (X.presheaf.stalk x))) ≠ ⊤ := by
    intro hcon
    have h1 : (hV.primeIdealOf ⟨η, hη⟩).asIdeal = ⊤ := by
      rw [h_ideal_eq_hyp_52, hcon, Ideal.comap_top]
    exact (hV.primeIdealOf ⟨η, hη⟩).isPrime.ne_top h1
  have hqp : (hV.primeIdealOf ⟨η, hη⟩).asIdeal ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro r hr
    by_contra hcon
    have hunit : IsUnit ((X.presheaf.germ V x hx).hom r) :=
      IsLocalization.map_units (S := X.presheaf.stalk x)
        (M := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) ⟨r, hcon⟩
    have h_mem_hyp_3360 : (X.presheaf.germ V x hx).hom r ∈
        Ideal.span ({(X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 j)} : Set (X.presheaf.stalk x)) := by
      rw [h_ideal_eq_hyp_52] at hr
      exact hr
    exact h_ideal_hyp_26 (Ideal.eq_top_of_isUnit_mem _ h_mem_hyp_3360 hunit)
  have hdisj : Disjoint ((hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl : Set (Γ(X, V)))
      ((hV.primeIdealOf ⟨η, hη⟩).asIdeal : Set (Γ(X, V))) := by
    rw [Set.disjoint_left]
    intro r hr hr'
    have hr1 : r ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := hr
    exact hr1 (hqp hr')
  have h_ideal_eq_hyp_46 : (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.comap (algebraMap (Γ(X, V)) (X.presheaf.stalk x))
        (Ideal.span ({(X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 j)} : Set (X.presheaf.stalk x))) :=
    h_ideal_eq_hyp_52
  have h_ideal_hyp : Ideal.map (algebraMap (Γ(X, V)) (X.presheaf.stalk x))
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 j)} : Set (X.presheaf.stalk x)) := by
    rw [h_ideal_eq_hyp_46]
    exact IsLocalization.map_under (M := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
      (S := X.presheaf.stalk x) _
  have hprime : (Ideal.span ({(X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 j)} :
      Set (X.presheaf.stalk x))).IsPrime := by
    rw [← h_ideal_hyp]
    exact IsLocalization.isPrime_of_isPrime_disjoint
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.presheaf.stalk x)
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal (hV.primeIdealOf ⟨η, hη⟩).isPrime hdisj
  have hnzd : (X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 j) ∈
      nonZeroDivisors (X.presheaf.stalk x) :=
    IsLocalization.nonZeroDivisors_le_comap (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) (schemes_curves_mem_of_scheme_lem_6 hV c j)
  have h_coeff_ne_zero_hyp_14 : IsIdealPrimeAbsExistsPred4 D x =
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 j)} : Set (X.presheaf.stalk x)) :=
    ideal_eq_lem_428 p hV c j D hD x hx
  have h_val_hyp_260 : IsIdealPrimeAbsExistsPred4 D η =
      Ideal.span ({(X.presheaf.germ V η hη).hom (c.artinGaloisDef_50 j)} : Set (X.presheaf.stalk η)) :=
    ideal_eq_lem_428 p hV c j D hD η hη
  have h_step_hyp_8930 : IsIdealPrimeAbsExistsPred4 D η = IsLocalRing.maximalIdeal (X.presheaf.stalk η) :=
    ideal_eq_of_prime_lem_6 p hV c j D hD x η hx hη hspec h_step_hyp_56530 artin_galois_exists_of_submodule_matrix_lem
  have h_ideal_le_hyp : IsIdealPrimeAbsExistsPred4 I η ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a :=
    (ideal_iff_lem_20 I η a).mp ha
  have h_ideal_hyp_144 : IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a =
      Ideal.map (algebraMap (Γ(X, V)) (X.presheaf.stalk η))
        (Ideal.span ({c.artinGaloisDef_50 j ^ a} : Set (Γ(X, V)))) := by
    rw [← h_step_hyp_8930, h_val_hyp_260, Ideal.span_singleton_pow, Ideal.map_span, h_eq_hyp_7392]
    simp [Set.image_singleton, map_pow]
  rw [h_coeff_ne_zero_hyp_14, Ideal.span_singleton_pow, ideal_eq_lem_140 I x ⟨V, hV⟩ hx,
    Ideal.map_le_iff_le_comap]
  intro g hg
  rw [Ideal.mem_comap]
  have h_mem_hyp_2110 : (X.presheaf.germ V η hη).hom g ∈ IsIdealPrimeAbsExistsPred4 I η :=
    schemes_curves_mem_of_ideal_lem_86 I η ⟨V, hV⟩ hη hg
  have core_arithmetic_exists_lem_630 : (X.presheaf.germ V η hη).hom g ∈
      Ideal.map (algebraMap (Γ(X, V)) (X.presheaf.stalk η))
        (Ideal.span ({c.artinGaloisDef_50 j ^ a} : Set (Γ(X, V)))) := by
    rw [← h_ideal_hyp_144]
    exact h_ideal_le_hyp h_mem_hyp_2110
  obtain ⟨w, hw⟩ := (IsLocalization.mem_map_algebraMap_iff
    (M := (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl) (S := X.presheaf.stalk η)).mp core_arithmetic_exists_lem_630
  have hw' : algebraMap (Γ(X, V)) (X.presheaf.stalk η) (g * (w.2 : Γ(X, V))) =
      algebraMap (Γ(X, V)) (X.presheaf.stalk η) ((w.1 : Γ(X, V))) := by
    rw [map_mul]
    exact hw
  obtain ⟨cc, hcc⟩ := (IsLocalization.eq_iff_exists
    (M := (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl)
    (S := X.presheaf.stalk η)).mp hw'
  have h_mem_hyp_228 : ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) ∈
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl := Submonoid.mul_mem _ cc.2 w.2.2
  have h_step_hyp_2964 : ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) * g ∈
      Ideal.span ({c.artinGaloisDef_50 j ^ a} : Set (Γ(X, V))) := by
    have heq : ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) * g = (cc : Γ(X, V)) * (w.1 : Γ(X, V)) := by
      rw [← hcc]
      ring
    rw [heq]
    exact Ideal.mul_mem_left _ _ w.1.2
  have h_step_hyp_63334 : (X.presheaf.germ V x hx).hom ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) ∉
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 j)} : Set (X.presheaf.stalk x)) := by
    intro hcon
    exact h_mem_hyp_228 (h_step_hyp_56714 _ hcon)
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp h_step_hyp_2964
  have hA : (X.presheaf.germ V x hx).hom ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) *
      (X.presheaf.germ V x hx).hom g ∈
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.artinGaloisDef_50 j) ^ a} : Set (X.presheaf.stalk x)) := by
    refine Ideal.mem_span_singleton.mpr ⟨(X.presheaf.germ V x hx).hom d, ?_⟩
    rw [← map_mul, hd, map_mul, map_pow]
  exact ideal_mem_of_prime_lem_20 _ hprime hnzd a _ _ h_step_hyp_63334 hA

private theorem schemes_curves_prop_of_ideal_scheme_lem_430 {Y : Scheme.{u}} {V : Y.Opens}
    (hV : IsAffineOpen V) (a b : Y) (ha : a ∈ V) (hb : b ∈ V)
    (h : (hV.primeIdealOf ⟨a, ha⟩).asIdeal ≤ (hV.primeIdealOf ⟨b, hb⟩).asIdeal) : a ⤳ b := by
  rw [specializes_iff_mem_closure, mem_closure_iff]
  intro W h_step_hyp_44176 h_step_hyp_63144
  have h_mem_hyp_1898 : b ∈ (⟨W, h_step_hyp_44176⟩ : Y.Opens) := h_step_hyp_63144
  obtain ⟨f, h_mem_hyp_3396, hbf⟩ :=
    hV.exists_basicOpen_le (⟨b, h_mem_hyp_1898⟩ : ↥(⟨W, h_step_hyp_44176⟩ : Y.Opens)) hb
  have hfb : f ∉ (hV.primeIdealOf ⟨b, hb⟩).asIdeal :=
    (ideal_iff_of_scheme_lem_10 hV b hb f).mp ((Scheme.mem_basicOpen Y f b hb).mp hbf)
  have matrix_eq_lem_2288 : f ∉ (hV.primeIdealOf ⟨a, ha⟩).asIdeal := fun hcon => hfb (h hcon)
  have haf : a ∈ Y.basicOpen f :=
    (Scheme.mem_basicOpen Y f a ha).mpr ((ideal_iff_of_scheme_lem_10 hV a ha f).mpr matrix_eq_lem_2288)
  exact ⟨a, SetLike.le_def.mp h_mem_hyp_3396 haf, rfl⟩

private theorem ideal_exists_of_prime_scheme_lem {Y : Scheme.{u}} {V : Y.Opens} (hV : IsAffineOpen V)
    (P : Ideal Γ(Y, V)) (hP : P.IsPrime) :
    ∃ (ξ : Y) (hξ : ξ ∈ V), (hV.primeIdealOf ⟨ξ, hξ⟩).asIdeal = P := by
  have hsub : Set.range hV.fromSpec.base ⊆ (V : Set Y) := hV.range_fromSpec.subset
  have hmem : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(Y, V)) ∈ V :=
    hsub (Set.mem_range_self _)
  refine ⟨hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(Y, V)), hmem, ?_⟩
  have h1 : hV.fromSpec.base (hV.primeIdealOf
      ⟨hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(Y, V)), hmem⟩) =
      hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(Y, V)) :=
    hV.fromSpec_primeIdealOf ⟨hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(Y, V)), hmem⟩
  exact congrArg PrimeSpectrum.asIdeal (hV.fromSpec.isOpenEmbedding.injective h1)

theorem schemes_curves_exists_of_ideal_irred_lem (D : X.IdealSheafData)
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : SchemesCurvesNs632 p U n),
      idealSchemeIdealDef_4 D U = ⊤ ∨ ∃ j : Fin n, idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {j})
    {C : Set X} (hC : IsIrreducible C) (h_subset_hyp_152 : C ⊆ (D.support : Set X))
    (h_step_hyp_22746 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C)
    (x : X) (hx : x ∈ C) :
    ∃ (V : X.Opens) (hV : IsAffineOpen V) (_ : x ∈ V) (hη : hC.genericPoint ∈ V) (n : ℕ)
      (c : SchemesCurvesNs632 p V n) (j : Fin n),
      idealSchemeIdealDef_4 D V = c.mvpolyPolyIdealDef_54 {j} ∧ hC.genericPoint ⤳ x ∧
        hC.genericPoint ∈ D.support ∧
        ∀ P : Ideal Γ(X, V), P.IsPrime → c.artinGaloisDef_50 j ∈ P →
          P ≤ (hV.primeIdealOf ⟨hC.genericPoint, hη⟩).asIdeal →
          P = (hV.primeIdealOf ⟨hC.genericPoint, hη⟩).asIdeal := by
  have h_closed_hyp_86 : IsClosed C := closed_prop_of_ideal_irred_lem D hC h_subset_hyp_152 h_step_hyp_22746
  have h_step_hyp_30938 : closure ({hC.genericPoint} : Set X) = closure C :=
    (QuasiSober.sober hC.closure isClosed_closure).choose_spec
  have hgen : closure ({hC.genericPoint} : Set X) = C := by
    rw [h_step_hyp_30938]
    exact h_closed_hyp_86.closure_eq
  have h_mem_hyp_2474 : hC.genericPoint ∈ C := by
    have h1 : hC.genericPoint ∈ closure ({hC.genericPoint} : Set X) := subset_closure rfl
    rwa [hgen] at h1
  have hspec : hC.genericPoint ⤳ x := by
    have h1 : x ∈ closure ({hC.genericPoint} : Set X) := by
      rw [hgen]
      exact hx
    exact specializes_iff_mem_closure.mpr h1
  obtain ⟨U, hxU, n, c, h_mem_hyp_3830⟩ := hloc x
  have h_mem_hyp_1918 : x ∈ D.support := h_subset_hyp_152 hx
  have coeff_ne_zero_of_val_lem : ¬ (idealSchemeIdealDef_4 D U = ⊤) := fun htop =>
    supp_prop_of_ideal_scheme_lem_2 D U htop x hxU h_mem_hyp_1918
  obtain ⟨j, h_step_hyp_40914⟩ := h_mem_hyp_3830.resolve_left coeff_ne_zero_of_val_lem
  obtain ⟨W, hxW, hW⟩ := Scheme.schemes_curves_mem_of_scheme_lem_38 x
  obtain ⟨f, hfU, hxf⟩ := hW.exists_basicOpen_le (⟨x, hxU⟩ : ↥U) hxW
  have h_step_hyp_28078 : IsAffineOpen (X.basicOpen f) := hW.basicOpen f
  have hVU : X.basicOpen f ≤ U := hfU
  have hxV : x ∈ X.basicOpen f := hxf
  have h_mem_hyp_1964 : hC.genericPoint ∈ X.basicOpen f := hspec.mem_open (X.basicOpen f).isOpen hxV
  have h_step_hyp_9514 : idealSchemeIdealDef_4 D (X.basicOpen f) = (c.core_arithmetic_prop_of_inj_lem hVU).mvpolyPolyIdealDef_54 {j} :=
    schemes_curves_eq_of_ideal_lem_314 hVU c D {j} h_step_hyp_40914
  refine ⟨X.basicOpen f, h_step_hyp_28078, hxV, h_mem_hyp_1964, n, c.core_arithmetic_prop_of_inj_lem hVU, j, h_step_hyp_9514, hspec, h_subset_hyp_152 h_mem_hyp_2474, ?_⟩
  intro P hP h_step_hyp_46074 h_abs_le_hyp_186
  obtain ⟨ξ, h_mem_hyp_2106, h_step_hyp_12890⟩ := ideal_exists_of_prime_scheme_lem h_step_hyp_28078 P hP
  have h_supp_mem_hyp : ξ ∈ D.support := by
    rw [supp_iff_of_ideal_lem_14,
      ideal_eq_lem_428 p h_step_hyp_28078 (c.core_arithmetic_prop_of_inj_lem hVU) j D h_step_hyp_9514 ξ h_mem_hyp_2106]
    intro htop
    have hu := Ideal.span_singleton_eq_top.mp htop
    have hnot :=
      (ideal_iff_of_scheme_lem_10 h_step_hyp_28078 ξ h_mem_hyp_2106 ((c.core_arithmetic_prop_of_inj_lem hVU).artinGaloisDef_50 j)).mp hu
    rw [h_step_hyp_12890] at hnot
    exact hnot h_step_hyp_46074
  have h_step_hyp_34904 : ξ ⤳ hC.genericPoint :=
    schemes_curves_prop_of_ideal_scheme_lem_430 h_step_hyp_28078 ξ hC.genericPoint h_mem_hyp_2106 h_mem_hyp_1964
      (by rw [h_step_hyp_12890]; exact h_abs_le_hyp_186)
  have h_step_hyp_63276 : closure ({ξ} : Set X) ⊆ (D.support : Set X) :=
    closure_minimal (Set.singleton_subset_iff.mpr h_supp_mem_hyp) D.support.2
  have h_subset_hyp_176 : C ⊆ closure ({ξ} : Set X) := by
    have h1 : closure ({hC.genericPoint} : Set X) ⊆ closure ({ξ} : Set X) :=
      closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp h_step_hyp_34904))
        isClosed_closure
    rwa [hgen] at h1
  have h_zmod_eq_hyp_14 : closure ({ξ} : Set X) = C :=
    h_step_hyp_22746 _ isIrreducible_singleton.closure h_subset_hyp_176 h_step_hyp_63276
  have h_mem_hyp_1594 : ξ ∈ C := by
    have h1 : ξ ∈ closure ({ξ} : Set X) := subset_closure rfl
    rwa [h_zmod_eq_hyp_14] at h1
  have h_step_hyp_304 : hC.genericPoint ⤳ ξ := by
    have h1 : ξ ∈ closure ({hC.genericPoint} : Set X) := by
      rw [hgen]
      exact h_mem_hyp_1594
    exact specializes_iff_mem_closure.mpr h1
  have h_sum_hyp_116 : (h_step_hyp_28078.primeIdealOf ⟨hC.genericPoint, h_mem_hyp_1964⟩).asIdeal ≤ P := by
    rw [← h_step_hyp_12890]
    exact ideal_le_of_scheme_lem_6 h_step_hyp_28078 hC.genericPoint ξ h_mem_hyp_1964 h_mem_hyp_2106 h_step_hyp_304
  exact le_antisymm h_abs_le_hyp_186 h_sum_hyp_116

theorem schemes_curves_prop_of_ideal_irred_lem (D : X.IdealSheafData)
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : SchemesCurvesNs632 p U n),
      idealSchemeIdealDef_4 D U = ⊤ ∨ ∃ j : Fin n, idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {j})
    {C : Set X} (hC : IsIrreducible C) (h_subset_hyp_152 : C ⊆ (D.support : Set X))
    (h_step_hyp_22746 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C)
    (I : X.IdealSheafData) (a : ℕ) (ha : (a : ℕ∞) ≤ idealIdealDef_62 I hC.genericPoint)
    (x : X) (hx : x ∈ C) :
    IsIdealPrimeAbsExistsPred4 I x ≤ IsIdealPrimeAbsExistsPred4 D x ^ a := by
  obtain ⟨V, hV, hxV, h_mem_hyp_1964, n, c, j, hD, hspec, h_step_hyp_56530, artin_galois_exists_of_submodule_matrix_lem⟩ :=
    schemes_curves_exists_of_ideal_irred_lem p D hloc hC h_subset_hyp_152 h_step_hyp_22746 x hx
  exact schemes_curves_le_of_ideal_prime_lem p hV c j D hD x hC.genericPoint hxV h_mem_hyp_1964 hspec
    h_step_hyp_56530 artin_galois_exists_of_submodule_matrix_lem I a ha

theorem ideal_eq_of_irred_lem (D : X.IdealSheafData)
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : SchemesCurvesNs632 p U n),
      idealSchemeIdealDef_4 D U = ⊤ ∨ ∃ j : Fin n, idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {j})
    {C : Set X} (hC : IsIrreducible C) (h_subset_hyp_152 : C ⊆ (D.support : Set X))
    (h_step_hyp_22746 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C) :
    IsIdealPrimeAbsExistsPred4 D hC.genericPoint =
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.genericPoint) := by
  obtain ⟨x, hx⟩ := hC.1
  obtain ⟨V, hV, hxV, h_mem_hyp_1964, n, c, j, hD, hspec, h_step_hyp_56530, artin_galois_exists_of_submodule_matrix_lem⟩ :=
    schemes_curves_exists_of_ideal_irred_lem p D hloc hC h_subset_hyp_152 h_step_hyp_22746 x hx
  exact ideal_eq_of_prime_lem_6 p hV c j D hD x hC.genericPoint hxV h_mem_hyp_1964 hspec
    h_step_hyp_56530 artin_galois_exists_of_submodule_matrix_lem

theorem schemes_curves_not_of_ideal_irred_lem (D : X.IdealSheafData)
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : SchemesCurvesNs632 p U n),
      idealSchemeIdealDef_4 D U = ⊤ ∨ ∃ j : Fin n, idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {j})
    {C : Set X} (hC : IsIrreducible C) (h_subset_hyp_152 : C ⊆ (D.support : Set X))
    (h_step_hyp_22746 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C)
    (I : X.IdealSheafData) (a : ℕ) (ha : idealIdealDef_62 I hC.genericPoint = (a : ℕ∞)) :
    ¬ IsIdealPrimeAbsExistsPred4 I hC.genericPoint ≤ IsIdealPrimeAbsExistsPred4 D hC.genericPoint ^ (a + 1) := by
  intro hcon
  rw [ideal_eq_of_irred_lem p D hloc hC h_subset_hyp_152 h_step_hyp_22746] at hcon
  have h : ((a + 1 : ℕ) : ℕ∞) ≤ idealIdealDef_62 I hC.genericPoint :=
    (ideal_iff_lem_20 I hC.genericPoint (a + 1)).mpr hcon
  rw [ha] at h
  have h2 : (a : ℕ∞) < ((a + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self a
  exact absurd h (not_le.mpr h2)

end SchemesCurvesNs936
