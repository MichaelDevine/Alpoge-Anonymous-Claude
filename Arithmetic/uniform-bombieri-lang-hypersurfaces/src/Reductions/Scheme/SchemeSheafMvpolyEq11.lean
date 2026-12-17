import Mathlib
import Reductions.MvPolynomial.MvpolySubmoduleLinearMapEq
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.MvPolynomial.MvpolyIdealLocalRing
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem ideal_eq_of_scheme_lem_6 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (s : Set Γ(X, U))
    (hcov : ∀ x : X, x ∈ U → ∃ t ∈ s, x ∈ X.basicOpen t) :
    Ideal.span s = ⊤ := by
  have h_step_21540 : (⨆ f : s, X.basicOpen (f : Γ(X, U))) = U := by
    refine le_antisymm (iSup_le fun f => Scheme.basicOpen_le (X := X) (f : Γ(X, U)))
      (SetLike.le_def.mpr ?_)
    intro x hx
    obtain ⟨t, aux_sym_1270, hxt⟩ := hcov x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨t, aux_sym_1270⟩, hxt⟩
  exact (IsAffineOpen.iSup_basicOpen_eq_self_iff hU).mp h_step_21540

private theorem mem_of_ideal_localization_lem {R S : Type*} [CommRing R] [CommRing S]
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

private theorem of_localization_ring_hom_lem_3 {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (M : Submonoid R) (hlocal : @IsLocalization R _ M S _ g.toAlgebra)
    (t : R) (ht : t ∈ M) : IsUnit (g t) := by
  let _ : Algebra R S := g.toAlgebra
  have : IsLocalization M S := hlocal
  have h1 : IsUnit (algebraMap R S t) := IsLocalization.map_units S (⟨t, ht⟩ : M)
  exact h1

private theorem mem_of_ideal_lem_41 {R : Type*} [CommRing R] (b : Ideal R)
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

theorem iff_of_scheme_sheaf_lem_8 {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I ≤ J ↔ ∀ x : X, sheafIdealDef I x ≤ sheafIdealDef J x := by
  refine ⟨fun h x => le_of_sheaf_lem_7 h x, fun h => ?_⟩
  rw [Scheme.IdealSheafData.le_def]
  intro U f hf
  have hU : IsAffineOpen U.1 := U.2
  have hlocal : ∀ (x : X) (hx : x ∈ U.1),
      @IsLocalization ↥Γ(X, U.1) _
        (IsAffineOpen.primeIdealOf hU ⟨x, hx⟩).asIdeal.primeCompl
        ↥(X.presheaf.stalk x) _ ((X.presheaf.germ U.1 x hx).hom.toAlgebra) := by
    intro x hx
    exact IsAffineOpen.isLocalization_stalk hU ⟨x, hx⟩
  have h_step_32330 : ∀ (x : X) (hx : x ∈ U.1) (t : Γ(X, U.1)),
      IsUnit ((X.presheaf.germ U.1 x hx).hom t) → x ∈ X.basicOpen t := by
    intro x hx t ht
    exact (Scheme.mem_basicOpen X t x hx).mpr ht
  have key : ∀ (x : X) (hx : x ∈ U.1),
      ∃ t : Γ(X, U.1), t * f ∈ J.ideal U ∧ x ∈ X.basicOpen t := by
    intro x hx
    have h_step_39648 : (X.presheaf.germ U.1 x hx).hom f ∈ sheafIdealDef I x := by
      rw [ideal_eq_of_sheaf_lem_2 I x U hx]
      exact Ideal.mem_map_of_mem _ hf
    have hmem : (X.presheaf.germ U.1 x hx).hom f ∈
        Ideal.map (X.presheaf.germ U.1 x hx).hom (J.ideal U) := by
      have hh := h x h_step_39648
      rwa [ideal_eq_of_sheaf_lem_2 J x U hx] at hh
    obtain ⟨t, h_step_14942, htf⟩ := mem_of_ideal_localization_lem (X.presheaf.germ U.1 x hx).hom
      (IsAffineOpen.primeIdealOf hU ⟨x, hx⟩).asIdeal.primeCompl (hlocal x hx) (J.ideal U) f hmem
    exact ⟨t, htf, h_step_32330 x hx t (of_localization_ring_hom_lem_3
      (X.presheaf.germ U.1 x hx).hom _ (hlocal x hx) t h_step_14942)⟩
  have h_step_26873 : Ideal.span {t : Γ(X, U.1) | t * f ∈ J.ideal U} = ⊤ := by
    refine ideal_eq_of_scheme_lem_6 hU {t : Γ(X, U.1) | t * f ∈ J.ideal U}
      (fun x hx => ?_)
    obtain ⟨t, htf, hxt⟩ := key x hx
    exact ⟨t, htf, hxt⟩
  exact mem_of_ideal_lem_41 (J.ideal U) f h_step_26873

theorem of_scheme_sheaf_lem_19 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (U : X.Opens) (h : schemeSheafComapDef_13 Z U = ⊤) (x : X) (hx : x ∈ U) : x ∉ Z.support := by
  intro h_step_48475
  obtain ⟨y, hy⟩ : x ∈ Set.range (⇑U.ι) := by
    rw [Scheme.Opens.range_ι]
    exact hx
  have h' : Z.comap U.ι = ⊤ := h
  have h2 := Scheme.IdealSheafData.support_comap Z U.ι
  have h3 : (⇑U.ι) y ∈ Z.support := by
    rw [hy]
    exact h_step_48475
  have h4 : y ∈ (Z.comap U.ι).support := by
    rw [h2]
    exact h3
  rw [h', Scheme.IdealSheafData.support_top] at h4
  exact h4

def schemeSheafDef_69 {X : Scheme.{u}} (I : X.IdealSheafData) {C : Set X}
    (hC : IsIrreducible C) : ℕ∞ :=
  aux_sym_9990 I hC.genericPoint

theorem eq_of_scheme_sheaf_lem_59 {X : Scheme.{u}} (I : X.IdealSheafData) {C : Set X}
    (hC : IsIrreducible C) :
    schemeSheafDef_69 I hC = aux_sym_9990 I hC.genericPoint := rfl

theorem of_scheme_sheaf_lem_82 {X : Scheme.{u}} (D : X.IdealSheafData)
    {C : Set X} (hC : IsIrreducible C) (h_step_30178 : C ⊆ (D.support : Set X))
    (h_step_20122 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C) :
    IsClosed C := by
  have hsupp : IsClosed ((D.support : Set X)) := D.support.2
  have hsub : closure C ⊆ (D.support : Set X) := closure_minimal h_step_30178 hsupp
  have heq : closure C = C := h_step_20122 (closure C) hC.closure subset_closure hsub
  rw [← heq]
  exact isClosed_closure

variable {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))

theorem ideal_of_sheaf_lem_4 {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : AuxNs4495 p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : schemeSheafComapDef_13 D V = c.finsetDef_119 {j}) (y : X) (hy : y ∈ V) :
    sheafIdealDef D y =
      Ideal.span ({(X.presheaf.germ V y hy).hom (c.aux_sym_271 j)} : Set (X.presheaf.stalk y)) := by
  have h1 : sheafIdealDef D y = Ideal.map (X.presheaf.germ V y hy).hom (D.ideal ⟨V, hV⟩) :=
    ideal_eq_of_sheaf_lem_2 D y ⟨V, hV⟩ hy
  have h2 : D.ideal ⟨V, hV⟩ = Ideal.span (c.aux_sym_271 '' (({j} : Finset (Fin n)) : Set (Fin n))) :=
    AuxNs4495.ideal_eq_of_sheaf_finset_lem c hV D {j} hD
  rw [h1, h2, Ideal.map_span]
  simp

theorem mem_of_sheaf_lem_9 {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : AuxNs4495 p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : schemeSheafComapDef_13 D V = c.finsetDef_119 {j}) (y : X) (hy : y ∈ V) (aux_sym_3988 : y ∈ D.support) :
    c.aux_sym_271 j ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal := by
  by_contra hcon
  let _ : Algebra (Γ(X, V)) (X.presheaf.stalk y) :=
    (X.presheaf.germ V y hy).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk y)
      (hV.primeIdealOf ⟨y, hy⟩).asIdeal := hV.isLocalization_stalk ⟨y, hy⟩
  have hunit : IsUnit ((X.presheaf.germ V y hy).hom (c.aux_sym_271 j)) :=
    IsLocalization.map_units (S := X.presheaf.stalk y)
      (M := (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl) ⟨c.aux_sym_271 j, hcon⟩
  refine (iff_of_sheaf_lem_13 D y).mp aux_sym_3988 ?_
  rw [ideal_of_sheaf_lem_4 p hV c j D hD y hy]
  exact Ideal.span_singleton_eq_top.mpr hunit

private theorem iff_of_scheme_lem_23 {Y : Scheme.{u}} {W : Y.Opens}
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

private theorem le_of_scheme_lem_45 {Y : Scheme.{u}} {W : Y.Opens}
    (hW : IsAffineOpen W) (a b : Y) (ha : a ∈ W) (hb : b ∈ W) (h : a ⤳ b) :
    (hW.primeIdealOf ⟨a, ha⟩).asIdeal ≤ (hW.primeIdealOf ⟨b, hb⟩).asIdeal := by
  intro f hf
  by_contra hcon
  have hb' : b ∈ Y.basicOpen f :=
    (Scheme.mem_basicOpen Y f b hb).mpr ((iff_of_scheme_lem_23 hW b hb f).mpr hcon)
  have ha' : a ∈ Y.basicOpen f := h.mem_open (Y.basicOpen f).isOpen hb'
  exact ((iff_of_scheme_lem_23 hW a ha f).mp
    ((Scheme.mem_basicOpen Y f a ha).mp ha')) hf

private theorem ideal_of_scheme_lem {Y : Scheme.{u}} {K : Type u} [Field K]
    {pr : Y ⟶ Spec (CommRingCat.of K)} {W : Y.Opens} (hW : IsAffineOpen W) {n : ℕ}
    (c : AuxNs4495 pr W n) (j : Fin n) (y : Y) (hy : y ∈ W)
    (h_step_40667 : c.aux_sym_271 j ∈ (hW.primeIdealOf ⟨y, hy⟩).asIdeal) :
    (Ideal.span ({(Y.presheaf.germ W y hy).hom (c.aux_sym_271 j)} :
      Set (Y.presheaf.stalk y))).IsPrime := by
  let h_step_9852 : Algebra (MvPolynomial (ULift.{u} (Fin n)) K) (Γ(Y, W)) := c.algebra
  have h_step_19020 : Algebra.Etale (MvPolynomial (ULift.{u} (Fin n)) K) (Γ(Y, W)) :=
    c.mvpoly_lem_101 hW
  let h_step_33530 : Algebra (Γ(Y, W)) (Y.presheaf.stalk y) :=
    (Y.presheaf.germ W y hy).hom.toAlgebra
  have h_step_7160 : ((hW.primeIdealOf ⟨y, hy⟩).asIdeal).IsPrime :=
    (hW.primeIdealOf ⟨y, hy⟩).isPrime
  have h_step_26072 : IsLocalization.AtPrime (Y.presheaf.stalk y)
      (hW.primeIdealOf ⟨y, hy⟩).asIdeal := hW.isLocalization_stalk ⟨y, hy⟩
  have h_step_13867 : mvpolyAlgHomDef_22 K n (Γ(Y, W)) j = c.aux_sym_271 j := by
    rw [mvpoly_alg_hom_lem_15]
    exact AuxNs4495.mvpoly_eq_lem_43 c j
  have h := ideal_alg_hom_of_local_ring_lem K n (Γ(Y, W))
    ((hW.primeIdealOf ⟨y, hy⟩).asIdeal) (Y.presheaf.stalk y) j
    (by rw [h_step_13867]; exact h_step_40667)
  rw [h_step_13867] at h
  exact h

theorem ideal_comap_of_sheaf_lem_2 {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : AuxNs4495 p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : schemeSheafComapDef_13 D V = c.finsetDef_119 {j}) (x η : X) (hx : x ∈ V) (hη : η ∈ V)
    (hspec : η ⤳ x) (h_step_50033 : η ∈ D.support)
    (aux_sym_2099 : ∀ P : Ideal Γ(X, V), P.IsPrime → c.aux_sym_271 j ∈ P →
      P ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal → P = (hV.primeIdealOf ⟨η, hη⟩).asIdeal) :
    (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.comap (X.presheaf.germ V x hx).hom
        (Ideal.span ({(X.presheaf.germ V x hx).hom (c.aux_sym_271 j)} :
          Set (X.presheaf.stalk x))) := by
  have h_step_4226 : c.aux_sym_271 j ∈ (hV.primeIdealOf ⟨η, hη⟩).asIdeal :=
    mem_of_sheaf_lem_9 p hV c j D hD η hη h_step_50033
  have h_step_50213 : (hV.primeIdealOf ⟨η, hη⟩).asIdeal ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    le_of_scheme_lem_45 hV η x hη hx hspec
  have aux_sym_2720 : (Ideal.span ({(X.presheaf.germ V x hx).hom (c.aux_sym_271 j)} :
      Set (X.presheaf.stalk x))).IsPrime :=
    ideal_of_scheme_lem hV c j x hx (h_step_50213 h_step_4226)
  have hPprime : (Ideal.comap (X.presheaf.germ V x hx).hom
      (Ideal.span ({(X.presheaf.germ V x hx).hom (c.aux_sym_271 j)} :
        Set (X.presheaf.stalk x)))).IsPrime := inferInstance
  have htP : c.aux_sym_271 j ∈ Ideal.comap (X.presheaf.germ V x hx).hom
      (Ideal.span ({(X.presheaf.germ V x hx).hom (c.aux_sym_271 j)} :
        Set (X.presheaf.stalk x))) := by
    rw [Ideal.mem_comap]
    exact Ideal.mem_span_singleton_self _
  have h_step_48530 : Ideal.map (X.presheaf.germ V x hx).hom
      (Ideal.span ({c.aux_sym_271 j} : Set Γ(X, V)))
      = Ideal.span ({(X.presheaf.germ V x hx).hom (c.aux_sym_271 j)} :
        Set (X.presheaf.stalk x)) := by
    rw [Ideal.map_span, Set.image_singleton]
  have hloc : @IsLocalization ↥Γ(X, V) _ (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      ↥(X.presheaf.stalk x) _ ((X.presheaf.germ V x hx).hom.toAlgebra) :=
    hV.isLocalization_stalk ⟨x, hx⟩
  have h_step_39703 : Ideal.comap (X.presheaf.germ V x hx).hom
      (Ideal.span ({(X.presheaf.germ V x hx).hom (c.aux_sym_271 j)} :
        Set (X.presheaf.stalk x)))
      ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal := by
    intro a ha
    rw [Ideal.mem_comap, ← h_step_48530] at ha
    obtain ⟨s, hs, hsa⟩ := mem_of_ideal_localization_lem (X.presheaf.germ V x hx).hom
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl hloc
      (Ideal.span ({c.aux_sym_271 j} : Set Γ(X, V))) a ha
    have hs' : s ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := hs
    have hsq : s ∉ (hV.primeIdealOf ⟨η, hη⟩).asIdeal := fun hcon => hs' (h_step_50213 hcon)
    have hle : Ideal.span ({c.aux_sym_271 j} : Set Γ(X, V)) ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal :=
      (Ideal.span_singleton_le_iff_mem _).mpr h_step_4226
    exact ((hV.primeIdealOf ⟨η, hη⟩).isPrime.mem_or_mem (hle hsa)).resolve_left hsq
  exact (aux_sym_2099 _ hPprime htP h_step_39703).symm

theorem local_ring_eq_of_sheaf_ideal_lem {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : AuxNs4495 p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : schemeSheafComapDef_13 D V = c.finsetDef_119 {j}) (x η : X) (_hx : x ∈ V) (hη : η ∈ V)
    (h_step_46299 : η ⤳ x) (h_step_50033 : η ∈ D.support)
    (aux_sym_2099 : ∀ P : Ideal Γ(X, V), P.IsPrime → c.aux_sym_271 j ∈ P →
      P ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal → P = (hV.primeIdealOf ⟨η, hη⟩).asIdeal) :
    sheafIdealDef D η = IsLocalRing.maximalIdeal (X.presheaf.stalk η) := by
  let _ : Algebra (Γ(X, V)) (X.presheaf.stalk η) :=
    (X.presheaf.germ V η hη).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk η)
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal := hV.isLocalization_stalk ⟨η, hη⟩
  have halg : (algebraMap (Γ(X, V)) (X.presheaf.stalk η)) = (X.presheaf.germ V η hη).hom := rfl
  have aux_sym_2720 : sheafIdealDef D η =
      Ideal.span ({(X.presheaf.germ V η hη).hom (c.aux_sym_271 j)} : Set (X.presheaf.stalk η)) :=
    ideal_of_sheaf_lem_4 p hV c j D hD η hη
  have h_step_9312 : (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.comap (X.presheaf.germ V η hη).hom
        (Ideal.span ({(X.presheaf.germ V η hη).hom (c.aux_sym_271 j)} :
          Set (X.presheaf.stalk η))) :=
    ideal_comap_of_sheaf_lem_2 p hV c j D hD η η hη hη specializes_rfl h_step_50033 aux_sym_2099
  have aux_sym_8036 : sheafIdealDef D η ≠ ⊤ := (iff_of_sheaf_lem_13 D η).mp h_step_50033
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
  refine le_antisymm (IsLocalRing.le_maximalIdeal aux_sym_8036) ?_
  rw [aux_sym_2720, ← h1, Ideal.map_le_iff_le_comap, halg]
  exact le_trans hsub (le_of_eq h_step_9312)

private theorem ideal_mem_lem_39 {A : Type*} [CommRing A] (τ : A)
    (hprime : (Ideal.span ({τ} : Set A)).IsPrime) (hnzd : τ ∈ nonZeroDivisors A) (a : ℕ) :
    ∀ s f : A, s ∉ Ideal.span ({τ} : Set A) →
      s * f ∈ Ideal.span ({τ ^ a} : Set A) → f ∈ Ideal.span ({τ ^ a} : Set A) := by
  induction a with
  | zero =>
      intro s f _ _
      rw [pow_zero, Ideal.span_singleton_one]
      exact Submodule.mem_top
  | succ b ih =>
      intro s f hs aux_sym_9274
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp aux_sym_9274
      have h_step_10664 : s * f ∈ Ideal.span ({τ} : Set A) := by
        refine Ideal.mem_span_singleton.mpr ⟨τ ^ b * d, ?_⟩
        rw [hd]
        ring
      have hf1 : f ∈ Ideal.span ({τ} : Set A) := (hprime.mem_or_mem h_step_10664).resolve_left hs
      obtain ⟨f', rfl⟩ := Ideal.mem_span_singleton.mp hf1
      have h_step_36715 : (s * f' - τ ^ b * d) * τ = 0 := by
        have h2 : (s * f' - τ ^ b * d) * τ = s * (τ * f') - τ ^ (b + 1) * d := by ring
        rw [h2, hd, sub_self]
      have hsf' : s * f' = τ ^ b * d :=
        eq_of_sub_eq_zero ((mem_nonZeroDivisors_iff.mp hnzd).2 _ h_step_36715)
      have hf' : f' ∈ Ideal.span ({τ ^ b} : Set A) :=
        ih s f' hs (Ideal.mem_span_singleton.mpr ⟨d, hsf'⟩)
      obtain ⟨e, he⟩ := Ideal.mem_span_singleton.mp hf'
      refine Ideal.mem_span_singleton.mpr ⟨e, ?_⟩
      rw [he]
      ring

theorem le_of_sheaf_ideal_lem {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : AuxNs4495 p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : schemeSheafComapDef_13 D V = c.finsetDef_119 {j}) (x η : X) (hx : x ∈ V) (hη : η ∈ V)
    (hspec : η ⤳ x) (h_step_50033 : η ∈ D.support)
    (aux_sym_2099 : ∀ P : Ideal Γ(X, V), P.IsPrime → c.aux_sym_271 j ∈ P →
      P ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal → P = (hV.primeIdealOf ⟨η, hη⟩).asIdeal)
    (I : X.IdealSheafData) (a : ℕ) (ha : (a : ℕ∞) ≤ aux_sym_9990 I η) :
    sheafIdealDef I x ≤ sheafIdealDef D x ^ a := by
  let _ : Algebra (Γ(X, V)) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hx⟩
  let _ : Algebra (Γ(X, V)) (X.presheaf.stalk η) := (X.presheaf.germ V η hη).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk η) (hV.primeIdealOf ⟨η, hη⟩).asIdeal :=
    hV.isLocalization_stalk ⟨η, hη⟩
  have h_step_42328 : (algebraMap (Γ(X, V)) (X.presheaf.stalk η)) = (X.presheaf.germ V η hη).hom := rfl
  have h_step_52515 : (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.comap (X.presheaf.germ V x hx).hom
        (Ideal.span ({(X.presheaf.germ V x hx).hom (c.aux_sym_271 j)} : Set (X.presheaf.stalk x))) :=
    ideal_comap_of_sheaf_lem_2 p hV c j D hD x η hx hη hspec h_step_50033 aux_sym_2099
  have h_step_50213 : ∀ z : Γ(X, V), (X.presheaf.germ V x hx).hom z ∈
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.aux_sym_271 j)} : Set (X.presheaf.stalk x)) →
      z ∈ (hV.primeIdealOf ⟨η, hη⟩).asIdeal := by
    intro z hz
    rw [h_step_52515]
    exact hz
  have h_step_8268 : (Ideal.span ({(X.presheaf.germ V x hx).hom (c.aux_sym_271 j)} :
      Set (X.presheaf.stalk x))) ≠ ⊤ := by
    intro hcon
    have h1 : (hV.primeIdealOf ⟨η, hη⟩).asIdeal = ⊤ := by
      rw [h_step_52515, hcon, Ideal.comap_top]
    exact (hV.primeIdealOf ⟨η, hη⟩).isPrime.ne_top h1
  have hqp : (hV.primeIdealOf ⟨η, hη⟩).asIdeal ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro r hr
    by_contra hcon
    have hunit : IsUnit ((X.presheaf.germ V x hx).hom r) :=
      IsLocalization.map_units (S := X.presheaf.stalk x)
        (M := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) ⟨r, hcon⟩
    have h_step_43806 : (X.presheaf.germ V x hx).hom r ∈
        Ideal.span ({(X.presheaf.germ V x hx).hom (c.aux_sym_271 j)} : Set (X.presheaf.stalk x)) := by
      rw [h_step_52515] at hr
      exact hr
    exact h_step_8268 (Ideal.eq_top_of_isUnit_mem _ h_step_43806 hunit)
  have hdisj : Disjoint ((hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl : Set (Γ(X, V)))
      ((hV.primeIdealOf ⟨η, hη⟩).asIdeal : Set (Γ(X, V))) := by
    rw [Set.disjoint_left]
    intro r hr hr'
    have hr1 : r ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := hr
    exact hr1 (hqp hr')
  have h_step_50253 : (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.comap (algebraMap (Γ(X, V)) (X.presheaf.stalk x))
        (Ideal.span ({(X.presheaf.germ V x hx).hom (c.aux_sym_271 j)} : Set (X.presheaf.stalk x))) :=
    h_step_52515
  have h_step_583 : Ideal.map (algebraMap (Γ(X, V)) (X.presheaf.stalk x))
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.aux_sym_271 j)} : Set (X.presheaf.stalk x)) := by
    rw [h_step_50253]
    exact IsLocalization.map_under (M := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
      (S := X.presheaf.stalk x) _
  have hprime : (Ideal.span ({(X.presheaf.germ V x hx).hom (c.aux_sym_271 j)} :
      Set (X.presheaf.stalk x))).IsPrime := by
    rw [← h_step_583]
    exact IsLocalization.isPrime_of_isPrime_disjoint
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.presheaf.stalk x)
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal (hV.primeIdealOf ⟨η, hη⟩).isPrime hdisj
  have hnzd : (X.presheaf.germ V x hx).hom (c.aux_sym_271 j) ∈
      nonZeroDivisors (X.presheaf.stalk x) :=
    IsLocalization.nonZeroDivisors_le_comap (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) (aux_mem_lem_652 hV c j)
  have h_step_14152 : sheafIdealDef D x =
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.aux_sym_271 j)} : Set (X.presheaf.stalk x)) :=
    ideal_of_sheaf_lem_4 p hV c j D hD x hx
  have h_step_41802 : sheafIdealDef D η =
      Ideal.span ({(X.presheaf.germ V η hη).hom (c.aux_sym_271 j)} : Set (X.presheaf.stalk η)) :=
    ideal_of_sheaf_lem_4 p hV c j D hD η hη
  have h_step_7857 : sheafIdealDef D η = IsLocalRing.maximalIdeal (X.presheaf.stalk η) :=
    local_ring_eq_of_sheaf_ideal_lem p hV c j D hD x η hx hη hspec h_step_50033 aux_sym_2099
  have h_step_1235 : sheafIdealDef I η ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a :=
    (local_ring_iff_of_sheaf_lem_2 I η a).mp ha
  have h_step_54274 : IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a =
      Ideal.map (algebraMap (Γ(X, V)) (X.presheaf.stalk η))
        (Ideal.span ({c.aux_sym_271 j ^ a} : Set (Γ(X, V)))) := by
    rw [← h_step_7857, h_step_41802, Ideal.span_singleton_pow, Ideal.map_span, h_step_42328]
    simp [Set.image_singleton, map_pow]
  rw [h_step_14152, Ideal.span_singleton_pow, ideal_eq_of_sheaf_lem_2 I x ⟨V, hV⟩ hx,
    Ideal.map_le_iff_le_comap]
  intro g hg
  rw [Ideal.mem_comap]
  have h_step_27380 : (X.presheaf.germ V η hη).hom g ∈ sheafIdealDef I η :=
    mem_of_sheaf_lem_7 I η ⟨V, hV⟩ hη hg
  have aux_sym_5024 : (X.presheaf.germ V η hη).hom g ∈
      Ideal.map (algebraMap (Γ(X, V)) (X.presheaf.stalk η))
        (Ideal.span ({c.aux_sym_271 j ^ a} : Set (Γ(X, V)))) := by
    rw [← h_step_54274]
    exact h_step_1235 h_step_27380
  obtain ⟨w, hw⟩ := (IsLocalization.mem_map_algebraMap_iff
    (M := (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl) (S := X.presheaf.stalk η)).mp aux_sym_5024
  have hw' : algebraMap (Γ(X, V)) (X.presheaf.stalk η) (g * (w.2 : Γ(X, V))) =
      algebraMap (Γ(X, V)) (X.presheaf.stalk η) ((w.1 : Γ(X, V))) := by
    rw [map_mul]
    exact hw
  obtain ⟨cc, hcc⟩ := (IsLocalization.eq_iff_exists
    (M := (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl)
    (S := X.presheaf.stalk η)).mp hw'
  have h_step_2511 : ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) ∈
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl := Submonoid.mul_mem _ cc.2 w.2.2
  have h_step_2567 : ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) * g ∈
      Ideal.span ({c.aux_sym_271 j ^ a} : Set (Γ(X, V))) := by
    have heq : ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) * g = (cc : Γ(X, V)) * (w.1 : Γ(X, V)) := by
      rw [← hcc]
      ring
    rw [heq]
    exact Ideal.mul_mem_left _ _ w.1.2
  have h_step_56086 : (X.presheaf.germ V x hx).hom ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) ∉
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.aux_sym_271 j)} : Set (X.presheaf.stalk x)) := by
    intro hcon
    exact h_step_2511 (h_step_50213 _ hcon)
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp h_step_2567
  have hA : (X.presheaf.germ V x hx).hom ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) *
      (X.presheaf.germ V x hx).hom g ∈
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.aux_sym_271 j) ^ a} : Set (X.presheaf.stalk x)) := by
    refine Ideal.mem_span_singleton.mpr ⟨(X.presheaf.germ V x hx).hom d, ?_⟩
    rw [← map_mul, hd, map_mul, map_pow]
  exact ideal_mem_lem_39 _ hprime hnzd a _ _ h_step_56086 hA

private theorem of_scheme_lem_363 {Y : Scheme.{u}} {V : Y.Opens}
    (hV : IsAffineOpen V) (a b : Y) (ha : a ∈ V) (hb : b ∈ V)
    (h : (hV.primeIdealOf ⟨a, ha⟩).asIdeal ≤ (hV.primeIdealOf ⟨b, hb⟩).asIdeal) : a ⤳ b := by
  rw [specializes_iff_mem_closure, mem_closure_iff]
  intro W h_step_39023 h_step_55926
  have h_step_23971 : b ∈ (⟨W, h_step_39023⟩ : Y.Opens) := h_step_55926
  obtain ⟨f, h_step_44254, hbf⟩ :=
    hV.exists_basicOpen_le (⟨b, h_step_23971⟩ : ↥(⟨W, h_step_39023⟩ : Y.Opens)) hb
  have hfb : f ∉ (hV.primeIdealOf ⟨b, hb⟩).asIdeal :=
    (iff_of_scheme_lem_23 hV b hb f).mp ((Scheme.mem_basicOpen Y f b hb).mp hbf)
  have aux_sym_8343 : f ∉ (hV.primeIdealOf ⟨a, ha⟩).asIdeal := fun hcon => hfb (h hcon)
  have haf : a ∈ Y.basicOpen f :=
    (Scheme.mem_basicOpen Y f a ha).mpr ((iff_of_scheme_lem_23 hV a ha f).mpr aux_sym_8343)
  exact ⟨a, SetLike.le_def.mp h_step_44254 haf, rfl⟩

private theorem eq_of_scheme_lem_297 {Y : Scheme.{u}} {V : Y.Opens} (hV : IsAffineOpen V)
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

theorem ideal_le_of_sheaf_lem (D : X.IdealSheafData)
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : AuxNs4495 p U n),
      schemeSheafComapDef_13 D U = ⊤ ∨ ∃ j : Fin n, schemeSheafComapDef_13 D U = c.finsetDef_119 {j})
    {C : Set X} (hC : IsIrreducible C) (h_step_30178 : C ⊆ (D.support : Set X))
    (h_step_20122 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C)
    (x : X) (hx : x ∈ C) :
    ∃ (V : X.Opens) (hV : IsAffineOpen V) (_ : x ∈ V) (hη : hC.genericPoint ∈ V) (n : ℕ)
      (c : AuxNs4495 p V n) (j : Fin n),
      schemeSheafComapDef_13 D V = c.finsetDef_119 {j} ∧ hC.genericPoint ⤳ x ∧
        hC.genericPoint ∈ D.support ∧
        ∀ P : Ideal Γ(X, V), P.IsPrime → c.aux_sym_271 j ∈ P →
          P ≤ (hV.primeIdealOf ⟨hC.genericPoint, hη⟩).asIdeal →
          P = (hV.primeIdealOf ⟨hC.genericPoint, hη⟩).asIdeal := by
  have h_step_36440 : IsClosed C := of_scheme_sheaf_lem_82 D hC h_step_30178 h_step_20122
  have h_step_27306 : closure ({hC.genericPoint} : Set X) = closure C :=
    (QuasiSober.sober hC.closure isClosed_closure).choose_spec
  have hgen : closure ({hC.genericPoint} : Set X) = C := by
    rw [h_step_27306]
    exact h_step_36440.closure_eq
  have h_step_31853 : hC.genericPoint ∈ C := by
    have h1 : hC.genericPoint ∈ closure ({hC.genericPoint} : Set X) := subset_closure rfl
    rwa [hgen] at h1
  have hspec : hC.genericPoint ⤳ x := by
    have h1 : x ∈ closure ({hC.genericPoint} : Set X) := by
      rw [hgen]
      exact hx
    exact specializes_iff_mem_closure.mpr h1
  obtain ⟨U, hxU, n, c, h_step_49023⟩ := hloc x
  have h_step_24302 : x ∈ D.support := h_step_30178 hx
  have aux_sym_8036 : ¬ (schemeSheafComapDef_13 D U = ⊤) := fun htop =>
    of_scheme_sheaf_lem_19 D U htop x hxU h_step_24302
  obtain ⟨j, h_step_36136⟩ := h_step_49023.resolve_left aux_sym_8036
  obtain ⟨W, hxW, hW⟩ := Scheme.mem_of_scheme_lem_32 x
  obtain ⟨f, hfU, hxf⟩ := hW.exists_basicOpen_le (⟨x, hxU⟩ : ↥U) hxW
  have h_step_24819 : IsAffineOpen (X.basicOpen f) := hW.basicOpen f
  have hVU : X.basicOpen f ≤ U := hfU
  have hxV : x ∈ X.basicOpen f := hxf
  have h_step_24977 : hC.genericPoint ∈ X.basicOpen f := hspec.mem_open (X.basicOpen f).isOpen hxV
  have h_step_8360 : schemeSheafComapDef_13 D (X.basicOpen f) = (c.aux_decl_105 hVU).finsetDef_119 {j} :=
    eq_of_sheaf_finset_lem_3 hVU c D {j} h_step_36136
  refine ⟨X.basicOpen f, h_step_24819, hxV, h_step_24977, n, c.aux_decl_105 hVU, j, h_step_8360, hspec, h_step_30178 h_step_31853, ?_⟩
  intro P hP h_step_40667 h_step_39703
  obtain ⟨ξ, h_step_27327, h_step_11376⟩ := eq_of_scheme_lem_297 h_step_24819 P hP
  have h_step_619 : ξ ∈ D.support := by
    rw [iff_of_sheaf_lem_13,
      ideal_of_sheaf_lem_4 p h_step_24819 (c.aux_decl_105 hVU) j D h_step_8360 ξ h_step_27327]
    intro htop
    have hu := Ideal.span_singleton_eq_top.mp htop
    have hnot :=
      (iff_of_scheme_lem_23 h_step_24819 ξ h_step_27327 ((c.aux_decl_105 hVU).aux_sym_271 j)).mp hu
    rw [h_step_11376] at hnot
    exact hnot h_step_40667
  have h_step_30771 : ξ ⤳ hC.genericPoint :=
    of_scheme_lem_363 h_step_24819 ξ hC.genericPoint h_step_27327 h_step_24977
      (by rw [h_step_11376]; exact h_step_39703)
  have h_step_56045 : closure ({ξ} : Set X) ⊆ (D.support : Set X) :=
    closure_minimal (Set.singleton_subset_iff.mpr h_step_619) D.support.2
  have h_step_36544 : C ⊆ closure ({ξ} : Set X) := by
    have h1 : closure ({hC.genericPoint} : Set X) ⊆ closure ({ξ} : Set X) :=
      closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp h_step_30771))
        isClosed_closure
    rwa [hgen] at h1
  have h_step_12015 : closure ({ξ} : Set X) = C :=
    h_step_20122 _ isIrreducible_singleton.closure h_step_36544 h_step_56045
  have h_step_19889 : ξ ∈ C := by
    have h1 : ξ ∈ closure ({ξ} : Set X) := subset_closure rfl
    rwa [h_step_12015] at h1
  have h_step_240 : hC.genericPoint ⤳ ξ := by
    have h1 : ξ ∈ closure ({hC.genericPoint} : Set X) := by
      rw [hgen]
      exact h_step_19889
    exact specializes_iff_mem_closure.mpr h1
  have h_step_22545 : (h_step_24819.primeIdealOf ⟨hC.genericPoint, h_step_24977⟩).asIdeal ≤ P := by
    rw [← h_step_11376]
    exact le_of_scheme_lem_45 h_step_24819 hC.genericPoint ξ h_step_24977 h_step_27327 h_step_240
  exact le_antisymm h_step_39703 h_step_22545

theorem le_of_sheaf_lem_2 (D : X.IdealSheafData)
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : AuxNs4495 p U n),
      schemeSheafComapDef_13 D U = ⊤ ∨ ∃ j : Fin n, schemeSheafComapDef_13 D U = c.finsetDef_119 {j})
    {C : Set X} (hC : IsIrreducible C) (h_step_30178 : C ⊆ (D.support : Set X))
    (h_step_20122 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C)
    (I : X.IdealSheafData) (a : ℕ) (ha : (a : ℕ∞) ≤ aux_sym_9990 I hC.genericPoint)
    (x : X) (hx : x ∈ C) :
    sheafIdealDef I x ≤ sheafIdealDef D x ^ a := by
  obtain ⟨V, hV, hxV, h_step_24977, n, c, j, hD, hspec, h_step_50033, aux_sym_2099⟩ :=
    ideal_le_of_sheaf_lem p D hloc hC h_step_30178 h_step_20122 x hx
  exact le_of_sheaf_ideal_lem p hV c j D hD x hC.genericPoint hxV h_step_24977 hspec
    h_step_50033 aux_sym_2099 I a ha

theorem local_ring_of_sheaf_lem (D : X.IdealSheafData)
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : AuxNs4495 p U n),
      schemeSheafComapDef_13 D U = ⊤ ∨ ∃ j : Fin n, schemeSheafComapDef_13 D U = c.finsetDef_119 {j})
    {C : Set X} (hC : IsIrreducible C) (h_step_30178 : C ⊆ (D.support : Set X))
    (h_step_20122 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C) :
    sheafIdealDef D hC.genericPoint =
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.genericPoint) := by
  obtain ⟨x, hx⟩ := hC.1
  obtain ⟨V, hV, hxV, h_step_24977, n, c, j, hD, hspec, h_step_50033, aux_sym_2099⟩ :=
    ideal_le_of_sheaf_lem p D hloc hC h_step_30178 h_step_20122 x hx
  exact local_ring_eq_of_sheaf_ideal_lem p hV c j D hD x hC.genericPoint hxV h_step_24977 hspec
    h_step_50033 aux_sym_2099

theorem le_of_sheaf_lem_4 (D : X.IdealSheafData)
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : AuxNs4495 p U n),
      schemeSheafComapDef_13 D U = ⊤ ∨ ∃ j : Fin n, schemeSheafComapDef_13 D U = c.finsetDef_119 {j})
    {C : Set X} (hC : IsIrreducible C) (h_step_30178 : C ⊆ (D.support : Set X))
    (h_step_20122 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C)
    (I : X.IdealSheafData) (a : ℕ) (ha : aux_sym_9990 I hC.genericPoint = (a : ℕ∞)) :
    ¬ sheafIdealDef I hC.genericPoint ≤ sheafIdealDef D hC.genericPoint ^ (a + 1) := by
  intro hcon
  rw [local_ring_of_sheaf_lem p D hloc hC h_step_30178 h_step_20122] at hcon
  have h : ((a + 1 : ℕ) : ℕ∞) ≤ aux_sym_9990 I hC.genericPoint :=
    (local_ring_iff_of_sheaf_lem_2 I hC.genericPoint (a + 1)).mpr hcon
  rw [ha] at h
  have h2 : (a : ℕ∞) < ((a + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self a
  exact absurd h (not_le.mpr h2)

end AuxNs6572
