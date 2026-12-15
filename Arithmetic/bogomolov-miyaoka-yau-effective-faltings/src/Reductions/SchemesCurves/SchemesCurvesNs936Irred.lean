import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1214

universe u v

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

private noncomputable def irredDef {α : Type u} [TopologicalSpace α] (y : α) :
    TopologicalSpace.IrreducibleCloseds α :=
  ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩

private noncomputable def primeSchemeDef (X : Scheme.{u}) (x : X)
    (p : PrimeSpectrum (X.presheaf.stalk x)) : X :=
  (X.fromSpecStalk x).base p

private theorem schemes_curves_iff_of_prime_scheme_lem (X : Scheme.{u}) (x : X)
    (p q : PrimeSpectrum (X.presheaf.stalk x)) :
    primeSchemeDef X x p ⤳ primeSchemeDef X x q ↔ p ⤳ q :=
  (AlgebraicGeometry.Scheme.Hom.isEmbedding (X.fromSpecStalk x)).toIsInducing.specializes_iff

private theorem prime_eq_of_scheme_lem (X : Scheme.{u}) (x : X) {y : X} (h : y ⤳ x) :
    ∃ p : PrimeSpectrum (X.presheaf.stalk x), primeSchemeDef X x p = y := by
  have hy : y ∈ Set.range (X.fromSpecStalk x).base := by
    rw [AlgebraicGeometry.Scheme.range_fromSpecStalk]; exact h
  obtain ⟨p, hp⟩ := hy
  exact ⟨p, hp⟩

private theorem schemes_curves_le_of_scheme_lem_92 (X : Scheme.{u}) (x : X) :
    ringKrullDim (X.presheaf.stalk x) ≤ topologicalKrullDim X := by
  have hmono : StrictMono (fun p : PrimeSpectrum (X.presheaf.stalk x) =>
      OrderDual.toDual (irredDef (primeSchemeDef X x p))) := by
    intro p q hpq
    refine OrderDual.toDual_lt_toDual.mpr ?_
    have h1 : primeSchemeDef X x p ⤳ primeSchemeDef X x q :=
      (schemes_curves_iff_of_prime_scheme_lem X x p q).mpr
        ((PrimeSpectrum.le_iff_specializes p q).mp hpq.le)
    have hle : irredDef (primeSchemeDef X x q) ≤
        irredDef (primeSchemeDef X x p) :=
      specializes_iff_closure_subset.mp h1
    refine lt_of_le_of_ne hle ?_
    intro h_zmod_eq_hyp_14
    have hc : closure {primeSchemeDef X x q} = closure {primeSchemeDef X x p} :=
      congrArg TopologicalSpace.IrreducibleCloseds.carrier h_zmod_eq_hyp_14
    have h2 : primeSchemeDef X x q ⤳ primeSchemeDef X x p :=
      specializes_iff_closure_subset.mpr hc.symm.subset
    have h3 : q ≤ p :=
      (PrimeSpectrum.le_iff_specializes q p).mpr
        ((schemes_curves_iff_of_prime_scheme_lem X x q p).mp h2)
    exact absurd (lt_of_lt_of_le hpq h3) (lt_irrefl p)
  have h4 : Order.krullDim (PrimeSpectrum (X.presheaf.stalk x)) ≤
      Order.krullDim ((TopologicalSpace.IrreducibleCloseds X)ᵒᵈ) :=
    Order.krullDim_le_of_strictMono _ hmono
  exact le_trans h4 (le_of_eq Order.krullDim_orderDual)

private theorem schemes_curves_prop_of_scheme_lem_366 (X : Scheme.{u}) :
    topologicalKrullDim X ≤ ⨆ x : X, ringKrullDim (X.presheaf.stalk x) := by
  unfold topologicalKrullDim
  refine iSup_le fun s => ?_
  obtain ⟨x, hx⟩ := QuasiSober.sober (s 0).isIrreducible' (s 0).isClosed'
  have hgen : ∀ i : Fin (s.length + 1), ∃ p : PrimeSpectrum (X.presheaf.stalk x),
      closure {primeSchemeDef X x p} = (s i).carrier := by
    intro i
    obtain ⟨y, hy⟩ := QuasiSober.sober (s i).isIrreducible' (s i).isClosed'
    have hsub : closure {x} ⊆ closure {y} := by
      rw [hy, hx]
      exact s.strictMono.monotone (Fin.zero_le i)
    obtain ⟨p, hp⟩ := prime_eq_of_scheme_lem X x (specializes_iff_closure_subset.mpr hsub)
    refine ⟨p, ?_⟩
    rw [hp]
    exact hy
  choose q hq using hgen
  have core_arithmetic_exists_lem_630 : ∀ i : Fin s.length,
      OrderDual.toDual (q i.castSucc) < OrderDual.toDual (q i.succ) := by
    intro i
    refine OrderDual.toDual_lt_toDual.mpr ?_
    have hlt : s i.castSucc < s i.succ := s.strictMono Fin.castSucc_lt_succ
    have hsub : closure {primeSchemeDef X x (q i.castSucc)} ⊆
        closure {primeSchemeDef X x (q i.succ)} := by
      rw [hq i.castSucc, hq i.succ]
      exact hlt.le
    have h1 : primeSchemeDef X x (q i.succ) ⤳ primeSchemeDef X x (q i.castSucc) :=
      specializes_iff_closure_subset.mpr hsub
    refine lt_of_le_of_ne
      ((PrimeSpectrum.le_iff_specializes (q i.succ) (q i.castSucc)).mpr
        ((schemes_curves_iff_of_prime_scheme_lem X x (q i.succ) (q i.castSucc)).mp h1)) ?_
    intro h_zmod_eq_hyp_14
    have h2 : closure {primeSchemeDef X x (q i.succ)} =
        closure {primeSchemeDef X x (q i.castSucc)} :=
      congrArg
        (fun z : PrimeSpectrum (X.presheaf.stalk x) => closure {primeSchemeDef X x z}) h_zmod_eq_hyp_14
    rw [hq i.succ, hq i.castSucc] at h2
    have h3 : s i.succ ≤ s i.castSucc := h2.subset
    exact absurd (lt_of_lt_of_le hlt h3) (lt_irrefl _)
  calc (s.length : WithBot ℕ∞)
      ≤ Order.krullDim ((PrimeSpectrum (X.presheaf.stalk x))ᵒᵈ) :=
        Order.LTSeries.length_le_krullDim
          (⟨s.length, fun i => OrderDual.toDual (q i), core_arithmetic_exists_lem_630⟩ :
            LTSeries ((PrimeSpectrum (X.presheaf.stalk x))ᵒᵈ))
    _ = ringKrullDim (X.presheaf.stalk x) := Order.krullDim_orderDual
    _ ≤ ⨆ y : X, ringKrullDim (X.presheaf.stalk y) :=
        le_iSup (fun y : X => ringKrullDim (X.presheaf.stalk y)) x

theorem schemes_curves_prop_of_scheme_lem_836 (X : Scheme.{u}) :
    topologicalKrullDim X = ⨆ x : X, ringKrullDim (X.presheaf.stalk x) :=
  le_antisymm (schemes_curves_prop_of_scheme_lem_366 X)
    (iSup_le fun x => schemes_curves_le_of_scheme_lem_92 X x)

theorem schemes_curves_le_of_scheme_lem_52 (X : Scheme.{u}) (x : X) :
    ringKrullDim (X.presheaf.stalk x) ≤ topologicalKrullDim X := by
  have h_eq_hyp_2418 : Topology.IsEmbedding (X.fromSpecStalk x).base :=
    AlgebraicGeometry.Scheme.Hom.isEmbedding (X.fromSpecStalk x)
  have h1 : ringKrullDim (X.presheaf.stalk x) ≤
      topologicalKrullDim (PrimeSpectrum (X.presheaf.stalk x)) :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).ge
  have h2 : topologicalKrullDim ↥(Spec (X.presheaf.stalk x)) ≤ topologicalKrullDim ↥X :=
    h_eq_hyp_2418.toIsInducing.topologicalKrullDim_le
  exact le_trans h1 h2

private theorem schemes_curves_prop_of_prime_scheme_lem {X : Scheme.{u}} (x : X)
    {a b : PrimeSpectrum (X.presheaf.stalk x)}
    (hab : (X.fromSpecStalk x).base a ⤳ (X.fromSpecStalk x).base b) : a ⤳ b := by
  have h_eq_hyp_2418 : Topology.IsEmbedding (X.fromSpecStalk x).base :=
    AlgebraicGeometry.Scheme.Hom.isEmbedding (X.fromSpecStalk x)
  exact h_eq_hyp_2418.toIsInducing.specializes_iff.mp hab

theorem schemes_curves_le_of_scheme_lem_74 (X : Scheme.{u}) (d : WithBot ℕ∞)
    (h : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ d) :
    topologicalKrullDim X ≤ d := by
  unfold topologicalKrullDim
  refine iSup_le fun p => ?_
  have hSM := p.strictMono
  have key : ∀ i : Fin (p.length + 1), ∃ z : X, closure ({z} : Set X) = (p i : Set X) := by
    intro i
    obtain ⟨z, hz⟩ := QuasiSober.sober (p i).isIrreducible' (p i).isClosed'
    exact ⟨z, hz⟩
  choose y hy using key
  have hspec : ∀ i j : Fin (p.length + 1), i ≤ j → y j ⤳ y i := by
    intro i j hij
    have hsub : (p i : Set X) ⊆ (p j : Set X) :=
      SetLike.coe_subset_coe.mpr (hSM.monotone hij)
    have hmem : y i ∈ closure ({y j} : Set X) := by
      rw [hy j]
      apply hsub
      rw [← hy i]
      exact subset_closure rfl
    exact specializes_iff_mem_closure.mpr hmem
  have hinj : Function.Injective y := by
    intro i j hij
    apply hSM.injective
    apply SetLike.coe_injective
    rw [← hy i, ← hy j, hij]
  have hrange : ∀ i : Fin (p.length + 1),
      ∃ z : PrimeSpectrum (X.presheaf.stalk (y 0)), (X.fromSpecStalk (y 0)).base z = y i := by
    intro i
    have hmem : y i ∈ Set.range (X.fromSpecStalk (y 0)).base := by
      rw [Scheme.range_fromSpecStalk]
      exact hspec 0 i (Fin.zero_le i)
    exact hmem
  choose q hq using hrange
  have hg : StrictMono (fun i : Fin (p.length + 1) => q i.rev) := by
    intro i j hij
    have hlt : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    have mvpoly_poly_submodule_exists_lem_6 : (X.fromSpecStalk (y 0)).base (q i.rev) ⤳ (X.fromSpecStalk (y 0)).base (q j.rev) := by
      rw [hq i.rev, hq j.rev]
      exact hspec j.rev i.rev hlt.le
    have hle : q i.rev ≤ q j.rev :=
      (PrimeSpectrum.le_iff_specializes _ _).mpr
        (schemes_curves_prop_of_prime_scheme_lem (y 0) mvpoly_poly_submodule_exists_lem_6)
    refine lt_of_le_of_ne hle ?_
    intro hcon
    have h_eventually_hyp_128 : q i.rev = q j.rev := hcon
    have h_step_hyp_19990 : y i.rev = y j.rev :=
      (hq i.rev).symm.trans
        ((congrArg (fun z : PrimeSpectrum (X.presheaf.stalk (y 0)) =>
          (X.fromSpecStalk (y 0)).base z) h_eventually_hyp_128).trans (hq j.rev))
    have h4 := congrArg Fin.rev (hinj h_step_hyp_19990)
    rw [Fin.rev_rev, Fin.rev_rev] at h4
    exact absurd h4 (ne_of_lt hij)
  have hlen : (p.length : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk (y 0)) :=
    le_iSup (fun t : LTSeries (PrimeSpectrum (X.presheaf.stalk (y 0))) => (t.length : WithBot ℕ∞))
      ⟨p.length, fun i => q i.rev, fun i => hg Fin.castSucc_lt_succ⟩
  exact le_trans hlen (h (y 0))

theorem schemes_curves_le_of_scheme_lem_58 {Y W : Scheme.{u}} (f : Y ⟶ W)
    [AlgebraicGeometry.Etale f] (y : Y) [IsNoetherianRing (Y.presheaf.stalk y)]
    [_root_.IsRegularLocalRing (W.presheaf.stalk (f.base y))] :
    ringKrullDim (Y.presheaf.stalk y) ≤ ringKrullDim (W.presheaf.stalk (f.base y)) := by
  have hft : (f.stalkMap y).hom.EssFiniteType :=
    AlgebraicGeometry.LocallyOfFiniteType.stalkMap f y
  have hfu : (f.stalkMap y).hom.FormallyUnramified :=
    AlgebraicGeometry.FormallyUnramified.stalkMap f y
  let h_step_hyp_48166 : Algebra (W.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) :=
    (f.stalkMap y).hom.toAlgebra
  have : IsLocalHom (algebraMap (W.presheaf.stalk (f.base y)) (Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
  have : Module.Flat (W.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) :=
    AlgebraicGeometry.Flat.stalkMap f y
  have : Algebra.EssFiniteType (W.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) := hft
  have : Algebra.FormallyUnramified (W.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) := hfu
  exact le_of_eq (SchemesCurvesNs936.schemes_curves_eq_lem_2826
    (W.presheaf.stalk (f.base y)) (Y.presheaf.stalk y))

theorem schemes_curves_eq_of_scheme_lem_770 {Y W : Scheme.{u}} (f : Y ⟶ W)
    [AlgebraicGeometry.Etale f] (y : Y) [IsNoetherianRing (Y.presheaf.stalk y)]
    [_root_.IsRegularLocalRing (W.presheaf.stalk (f.base y))] :
    ringKrullDim (Y.presheaf.stalk y) = ringKrullDim (W.presheaf.stalk (f.base y)) := by
  have hft : (f.stalkMap y).hom.EssFiniteType :=
    AlgebraicGeometry.LocallyOfFiniteType.stalkMap f y
  have hfu : (f.stalkMap y).hom.FormallyUnramified :=
    AlgebraicGeometry.FormallyUnramified.stalkMap f y
  let h_step_hyp_48166 : Algebra (W.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) :=
    (f.stalkMap y).hom.toAlgebra
  have : IsLocalHom (algebraMap (W.presheaf.stalk (f.base y)) (Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
  have : Module.Flat (W.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) :=
    AlgebraicGeometry.Flat.stalkMap f y
  have : Algebra.EssFiniteType (W.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) := hft
  have : Algebra.FormallyUnramified (W.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) := hfu
  exact SchemesCurvesNs936.schemes_curves_eq_lem_2826
    (W.presheaf.stalk (f.base y)) (Y.presheaf.stalk y)

private theorem closed_prop_of_scheme_lem_36 (A : Scheme.{u}) [IsAffine A] (a : A) :
    ∃ x : A, IsClosed ({x} : Set A) := by
  have h : ↥A ≃ₜ PrimeSpectrum ↥Γ(A, ⊤) := Scheme.homeoOfIso A.isoSpec
  have hp : PrimeSpectrum ↥Γ(A, ⊤) := h a
  obtain ⟨M, hM, -⟩ := Ideal.exists_le_maximal hp.asIdeal hp.isPrime.ne_top
  refine ⟨h.symm ⟨M, hM.isPrime⟩, ?_⟩
  have hq : IsClosed ({(⟨M, hM.isPrime⟩ : PrimeSpectrum ↥Γ(A, ⊤))} :
      Set (PrimeSpectrum ↥Γ(A, ⊤))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr hM
  have h2 := h.symm.isClosedMap _ hq
  rwa [Set.image_singleton] at h2

theorem closed_scheme_prop_lem {X : Scheme.{u}} (U : X.Opens)
    (hU : IsAffineOpen U) (coeff_ne_zero_of_val_lem : (U : Set X).Nonempty) :
    ∃ x : U.toScheme, IsClosed ({x} : Set U.toScheme) := by
  have : IsAffine U.toScheme := hU
  obtain ⟨x0, hx0⟩ := coeff_ne_zero_of_val_lem
  exact closed_prop_of_scheme_lem_36 U.toScheme ⟨x0, hx0⟩

theorem closed_scheme_mem_lem {X : Scheme.{u}} (U : X.Opens)
    (hU : IsAffineOpen U) (coeff_ne_zero_of_val_lem : (U : Set X).Nonempty) :
    ∃ x : X, ∃ hx : x ∈ U, IsClosed ({(⟨x, hx⟩ : U.toScheme)} : Set U.toScheme) := by
  obtain ⟨x, hx⟩ := closed_scheme_prop_lem U hU coeff_ne_zero_of_val_lem
  obtain ⟨y, hy⟩ := x
  exact ⟨y, hy, hx⟩

private theorem schemes_curves_le_lem_356 (R : CommRingCat.{u}) :
    topologicalKrullDim ↥(Spec R) ≤ ringKrullDim ↥R := by
  have h : topologicalKrullDim (PrimeSpectrum ↥R) = ringKrullDim ↥R :=
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim ↥R
  exact le_of_eq h

private theorem mvpoly_poly_le_lem_132 (k : Type u) [Field k] (m : ℕ) :
    topologicalKrullDim ↥(AffineSpace (ULift.{u} (Fin m)) (Spec (CommRingCat.of k))) ≤
      ringKrullDim (MvPolynomial (ULift.{u} (Fin m)) k) := by
  let e := Scheme.homeoOfIso (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k))
  have h3 := (Homeomorph.isEmbedding e).toIsInducing.topologicalKrullDim_le
  exact h3.trans
    (schemes_curves_le_lem_356
      (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k)))

private theorem mvpoly_poly_le_lem_10 (k : Type u) [Field k] (m : ℕ) :
    ringKrullDim (MvPolynomial (ULift.{u} (Fin m)) k) ≤ ((m : ℕ∞) : WithBot ℕ∞) := by
  have he : ringKrullDim (MvPolynomial (ULift.{u} (Fin m)) k)
      = ringKrullDim (MvPolynomial (Fin m) k) :=
    ringKrullDim_eq_of_ringEquiv
      (MvPolynomial.renameEquiv k (Equiv.ulift : ULift.{u} (Fin m) ≃ Fin m)).toRingEquiv
  rw [he]
  simp

theorem schemes_curves_le_of_scheme_lem_64 {k : Type u} [Field k] {m : ℕ} {Y : Scheme.{u}}
    (c : Y ⟶ AffineSpace (ULift.{u} (Fin m)) (Spec (CommRingCat.of k)))
    [AlgebraicGeometry.Etale c] (y : Y) [IsNoetherianRing (Y.presheaf.stalk y)] :
    ringKrullDim (Y.presheaf.stalk y) ≤ ((m : ℕ∞) : WithBot ℕ∞) := by
  have hreg : _root_.IsRegularLocalRing
      ((AffineSpace (ULift.{u} (Fin m)) (Spec (CommRingCat.of k))).presheaf.stalk (c.base y)) :=
    schemes_curves_prop_lem_434 k (ULift.{u} (Fin m)) (c.base y)
  have h1 : ringKrullDim (Y.presheaf.stalk y) ≤
      ringKrullDim ((AffineSpace (ULift.{u} (Fin m)) (Spec (CommRingCat.of k))).presheaf.stalk
        (c.base y)) := schemes_curves_le_of_scheme_lem_58 c y
  have h2 := schemes_curves_le_of_scheme_lem_52
      (AffineSpace (ULift.{u} (Fin m)) (Spec (CommRingCat.of k))) (c.base y)
  exact h1.trans (h2.trans ((mvpoly_poly_le_lem_132 k m).trans
    (mvpoly_poly_le_lem_10 k m)))

private theorem ideal_eq_lem_64 {A B : Type u} [CommRing A] [CommRing B] (φ : A ≃+* B)
    (I : Ideal A) : Ideal.comap (φ : A →+* B) (Ideal.comap (φ.symm : B →+* A) I) = I := by
  refine Ideal.ext fun a => ?_
  have h : (φ.symm : B →+* A) ((φ : A →+* B) a) = a := φ.symm_apply_apply a
  constructor
  · intro hmem
    have h_mem_hyp_2002 : (φ.symm : B →+* A) ((φ : A →+* B) a) ∈ I := hmem
    rwa [h] at h_mem_hyp_2002
  · intro hmem
    show (φ.symm : B →+* A) ((φ : A →+* B) a) ∈ I
    rw [h]
    exact hmem

private theorem ideal_eq_lem_44 {A B : Type u} [CommRing A] [CommRing B] (φ : A ≃+* B)
    (J : Ideal B) : Ideal.comap (φ.symm : B →+* A) (Ideal.comap (φ : A →+* B) J) = J := by
  refine Ideal.ext fun b => ?_
  have h : (φ : A →+* B) ((φ.symm : B →+* A) b) = b := φ.apply_symm_apply b
  constructor
  · intro hmem
    have h_mem_hyp_2002 : (φ : A →+* B) ((φ.symm : B →+* A) b) ∈ J := hmem
    rwa [h] at h_mem_hyp_2002
  · intro hmem
    show (φ : A →+* B) ((φ.symm : B →+* A) b) ∈ J
    rw [h]
    exact hmem

private theorem ideal_prime_eq_lem_42 {A B : Type u} [CommRing A] [CommRing B] (φ : A ≃+* B)
    (s : LTSeries (PrimeSpectrum B)) :
    ∃ t : LTSeries (PrimeSpectrum A), t.length = s.length ∧
      t.last.asIdeal = Ideal.comap (φ : A →+* B) s.last.asIdeal := by
  have hmono : Monotone (PrimeSpectrum.comap (φ : A →+* B)) := by
    intro p q h
    rw [← PrimeSpectrum.asIdeal_le_asIdeal, PrimeSpectrum.comap_asIdeal,
      PrimeSpectrum.comap_asIdeal]
    exact Ideal.comap_mono ((PrimeSpectrum.asIdeal_le_asIdeal p q).mpr h)
  have hinj : Function.Injective (PrimeSpectrum.comap (φ : A →+* B)) := by
    intro p q h
    have h' : Ideal.comap (φ : A →+* B) p.asIdeal = Ideal.comap (φ : A →+* B) q.asIdeal := by
      rw [← PrimeSpectrum.comap_asIdeal, ← PrimeSpectrum.comap_asIdeal, h]
    have h2 := congrArg (Ideal.comap (φ.symm : B →+* A)) h'
    rw [ideal_eq_lem_44 φ p.asIdeal, ideal_eq_lem_44 φ q.asIdeal] at h2
    exact PrimeSpectrum.ext h2
  have hstrict := hmono.strictMono_of_injective hinj
  exact ⟨⟨s.length, fun i => PrimeSpectrum.comap (φ : A →+* B) (s i), fun i => hstrict (s.step i)⟩,
    rfl, rfl⟩

private theorem poly_ideal_eq_lem_4 {S : Type u} [CommRing S] (I : Ideal S) :
    Ideal.comap (Polynomial.C : S →+* Polynomial S) (I.map (Polynomial.C : S →+* Polynomial S))
      = I := by
  refine Ideal.ext fun a => ?_
  constructor
  · intro h
    have h2 : (Polynomial.C a) ∈ I.map (Polynomial.C : S →+* Polynomial S) := h
    have h3 := (Ideal.mem_map_C_iff).mp h2 0
    simpa using h3
  · intro h
    exact Ideal.mem_map_of_mem _ h

private theorem poly_ideal_prop_lem {S : Type u} [CommRing S] [IsJacobsonRing S]
    (M' : Ideal (Polynomial S)) (hM' : M'.IsMaximal) :
    (Ideal.comap (Polynomial.C : S →+* Polynomial S) M').IsMaximal := by
  have := hM'
  have hint : ((Ideal.Quotient.mk M').comp (Polynomial.C : S →+* Polynomial S)).IsIntegral :=
    Polynomial.quotient_mk_comp_C_isIntegral_of_isJacobsonRing M'
  have hbot : (⊥ : Ideal (Polynomial S ⧸ M')).IsMaximal := by
    let h_step_hyp_62690 : Field (Polynomial S ⧸ M') := Ideal.Quotient.field M'
    exact Ideal.bot_isMaximal
  have hmax := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal'
    ((Ideal.Quotient.mk M').comp (Polynomial.C : S →+* Polynomial S)) hint
    (⊥ : Ideal (Polynomial S ⧸ M'))
  have det_exists_lem_30 : Ideal.comap ((Ideal.Quotient.mk M').comp (Polynomial.C : S →+* Polynomial S))
      (⊥ : Ideal (Polynomial S ⧸ M')) = Ideal.comap (Polynomial.C : S →+* Polynomial S) M' := by
    refine Ideal.ext fun a => ?_
    rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_bot, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem]
  rw [← det_exists_lem_30]
  exact hmax

private theorem poly_ne_of_ideal_lem {S : Type u} [CommRing S] (N : Ideal S) (hN : N.IsMaximal)
    (M' : Ideal (Polynomial S)) (hM' : M'.IsMaximal) :
    N.map (Polynomial.C : S →+* Polynomial S) ≠ M' := by
  intro h
  have hX : (Polynomial.X : Polynomial S) ∉ M' := by
    rw [← h]
    intro hmem
    have h1 := (Ideal.mem_map_C_iff).mp hmem 1
    rw [Polynomial.coeff_X_one] at h1
    exact hN.ne_top ((Ideal.eq_top_iff_one N).mpr h1)
  obtain ⟨y, i, hi, hyi⟩ := hM'.exists_inv hX
  rw [← h] at hi
  have hc := (Ideal.mem_map_C_iff).mp hi 0
  have h0 : (y * Polynomial.X + i).coeff 0 = (1 : Polynomial S).coeff 0 := by rw [hyi]
  rw [Polynomial.coeff_add, Polynomial.coeff_one_zero, Polynomial.mul_coeff_zero,
    Polynomial.coeff_X_zero, mul_zero, zero_add] at h0
  have matrix_linear_le_lem_796 : (1 : S) ∈ N := by rw [← h0]; exact hc
  exact hN.ne_top ((Ideal.eq_top_iff_one N).mpr matrix_linear_le_lem_796)

private theorem mvpoly_poly_ideal_eq_lem_118 (k : Type u) [Field k] :
    ∀ (m : ℕ) (M : Ideal (MvPolynomial (Fin m) k)), M.IsMaximal →
      ∃ s : LTSeries (PrimeSpectrum (MvPolynomial (Fin m) k)),
        s.length = m ∧ s.last.asIdeal = M := by
  intro m
  induction m with
  | zero =>
    intro M hM
    exact ⟨RelSeries.singleton _ ⟨M, hM.isPrime⟩, rfl, rfl⟩
  | succ n ih =>
    intro M hM
    have := hM
    have matrix_eq_zero_lem_168 : IsJacobsonRing (MvPolynomial (Fin n) k) := by
      have : Algebra.FiniteType k (MvPolynomial (Fin n) k) := inferInstance
      exact isJacobsonRing_of_finiteType (A := k)
    let φ : MvPolynomial (Fin (n + 1)) k ≃+* Polynomial (MvPolynomial (Fin n) k) :=
      (MvPolynomial.finSuccEquiv k n).toRingEquiv
    let M' : Ideal (Polynomial (MvPolynomial (Fin n) k)) :=
      Ideal.comap
        (φ.symm : Polynomial (MvPolynomial (Fin n) k) →+* MvPolynomial (Fin (n + 1)) k) M
    have h_step_hyp_33084 : M'.IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective φ.symm)
    let N : Ideal (MvPolynomial (Fin n) k) :=
      Ideal.comap
        (Polynomial.C : MvPolynomial (Fin n) k →+* Polynomial (MvPolynomial (Fin n) k)) M'
    have h_step_hyp_8088 : N.IsMaximal := poly_ideal_prop_lem M' h_step_hyp_33084
    obtain ⟨t, h_le_hyp_1820, h_step_hyp_9968⟩ := ih N h_step_hyp_8088
    have hFs : StrictMono (fun p : PrimeSpectrum (MvPolynomial (Fin n) k) =>
        (⟨p.asIdeal.map
            (Polynomial.C : MvPolynomial (Fin n) k →+* Polynomial (MvPolynomial (Fin n) k)),
          (Ideal.isPrime_map_C_iff_isPrime p.asIdeal).mpr p.isPrime⟩ :
          PrimeSpectrum (Polynomial (MvPolynomial (Fin n) k)))) := by
      refine Monotone.strictMono_of_injective ?_ ?_
      · intro p q hpq
        rw [← PrimeSpectrum.asIdeal_le_asIdeal]
        exact Ideal.map_mono ((PrimeSpectrum.asIdeal_le_asIdeal p q).mpr hpq)
      · intro p q hpq
        have h' : p.asIdeal.map
              (Polynomial.C : MvPolynomial (Fin n) k →+* Polynomial (MvPolynomial (Fin n) k))
            = q.asIdeal.map
              (Polynomial.C : MvPolynomial (Fin n) k →+* Polynomial (MvPolynomial (Fin n) k)) :=
          congrArg PrimeSpectrum.asIdeal hpq
        refine PrimeSpectrum.ext ?_
        rw [← poly_ideal_eq_lem_4 p.asIdeal, ← poly_ideal_eq_lem_4 q.asIdeal, h']
    let t1 : LTSeries (PrimeSpectrum (Polynomial (MvPolynomial (Fin n) k))) :=
      ⟨t.length, fun i => ⟨(t i).asIdeal.map
          (Polynomial.C : MvPolynomial (Fin n) k →+* Polynomial (MvPolynomial (Fin n) k)),
        (Ideal.isPrime_map_C_iff_isPrime (t i).asIdeal).mpr (t i).isPrime⟩,
        fun i => hFs (t.step i)⟩
    have h_ideal_hyp_22 : t1.last.asIdeal = N.map
        (Polynomial.C : MvPolynomial (Fin n) k →+* Polynomial (MvPolynomial (Fin n) k)) := by
      show (t.last).asIdeal.map
          (Polynomial.C : MvPolynomial (Fin n) k →+* Polynomial (MvPolynomial (Fin n) k)) = _
      rw [h_step_hyp_9968]
    have hle : t1.last.asIdeal ≤ M' := by
      rw [h_ideal_hyp_22]
      exact Ideal.map_le_iff_le_comap.mpr le_rfl
    have hlt : t1.last <
        (⟨M', h_step_hyp_33084.isPrime⟩ : PrimeSpectrum (Polynomial (MvPolynomial (Fin n) k))) := by
      refine lt_of_le_of_ne ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp hle) ?_
      intro h_zmod_eq_hyp_14
      have h_step_hyp_26834 : t1.last.asIdeal = M' := congrArg PrimeSpectrum.asIdeal h_zmod_eq_hyp_14
      rw [h_ideal_hyp_22] at h_step_hyp_26834
      exact poly_ne_of_ideal_lem N h_step_hyp_8088 M' h_step_hyp_33084 h_step_hyp_26834
    obtain ⟨s, h_step_hyp_43748, h_step_hyp_39722⟩ := ideal_prime_eq_lem_42 φ (t1.snoc _ hlt)
    refine ⟨s, ?_, ?_⟩
    · rw [h_step_hyp_43748]
      show t.length + 1 = n + 1
      rw [h_le_hyp_1820]
    · rw [h_step_hyp_39722, RelSeries.last_snoc]
      exact ideal_eq_lem_64 φ M

private theorem mvpoly_poly_ideal_eq_lem_98 (k : Type u) [Field k] (m : ℕ)
    (M : Ideal (MvPolynomial (ULift.{u} (Fin m)) k)) (hM : M.IsMaximal) :
    ∃ s : LTSeries (PrimeSpectrum (MvPolynomial (ULift.{u} (Fin m)) k)),
      s.length = m ∧ s.last.asIdeal = M := by
  have := hM
  let φ : MvPolynomial (ULift.{u} (Fin m)) k ≃+* MvPolynomial (Fin m) k :=
    (MvPolynomial.renameEquiv k (Equiv.ulift : ULift.{u} (Fin m) ≃ Fin m)).toRingEquiv
  have hmax :
      (Ideal.comap (φ.symm : MvPolynomial (Fin m) k →+* MvPolynomial (ULift.{u} (Fin m)) k)
        M).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective φ.symm)
  obtain ⟨t, h_le_hyp_1820, h_step_hyp_9968⟩ := mvpoly_poly_ideal_eq_lem_118 k m _ hmax
  obtain ⟨s, h_step_hyp_43748, h_step_hyp_39722⟩ := ideal_prime_eq_lem_42 φ t
  refine ⟨s, by rw [h_step_hyp_43748, h_le_hyp_1820], ?_⟩
  rw [h_step_hyp_39722, h_step_hyp_9968]
  exact ideal_eq_lem_64 φ M

private theorem schemes_curves_le_of_inj_scheme_lem (X : Scheme.{u}) (x : X) (n : ℕ)
    (z : Fin (n + 1) → X) (hspec : ∀ i, z i ⤳ x)
    (hmono : ∀ i j : Fin (n + 1), i < j → z i ⤳ z j) (hinj : Function.Injective z) :
    ((n : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := by
  choose q hq using fun i => prime_eq_of_scheme_lem X x (hspec i)
  have core_arithmetic_exists_lem_630 : ∀ i : Fin n, q i.castSucc < q i.succ := by
    intro i
    have h1 : primeSchemeDef X x (q i.castSucc) ⤳ primeSchemeDef X x (q i.succ) := by
      rw [hq i.castSucc, hq i.succ]
      exact hmono _ _ Fin.castSucc_lt_succ
    have hle : q i.castSucc ≤ q i.succ :=
      (PrimeSpectrum.le_iff_specializes _ _).mpr
        ((schemes_curves_iff_of_prime_scheme_lem X x _ _).mp h1)
    refine lt_of_le_of_ne hle ?_
    intro h_zmod_eq_hyp_14
    have hz : z i.castSucc = z i.succ := by
      rw [← hq i.castSucc, ← hq i.succ, h_zmod_eq_hyp_14]
    exact absurd (hinj hz) Fin.castSucc_lt_succ.ne
  have hlen : ((n : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) :=
    le_iSup (fun t : LTSeries (PrimeSpectrum (X.presheaf.stalk x)) => (t.length : WithBot ℕ∞))
      ⟨n, q, core_arithmetic_exists_lem_630⟩
  have hcast : ((n : ℕ∞) : WithBot ℕ∞) = ((n : ℕ) : WithBot ℕ∞) := by norm_cast
  rw [hcast]
  exact hlen

private theorem schemes_curves_le_of_closed_lem (k : Type u) [Field k] (m : ℕ)
    (x : ↥(AffineSpace (ULift.{u} (Fin m)) (Spec (CommRingCat.of k))))
    (hx : IsClosed ({x} : Set ↥(AffineSpace (ULift.{u} (Fin m)) (Spec (CommRingCat.of k))))) :
    ((m : ℕ∞) : WithBot ℕ∞) ≤
      ringKrullDim
        ((AffineSpace (ULift.{u} (Fin m)) (Spec (CommRingCat.of k))).presheaf.stalk x) := by
  let e : ↥(AffineSpace (ULift.{u} (Fin m)) (Spec (CommRingCat.of k))) ≃ₜ
      PrimeSpectrum (MvPolynomial (ULift.{u} (Fin m)) k) :=
    Scheme.homeoOfIso (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k))
  have hclosed : IsClosed ({e x} : Set (PrimeSpectrum (MvPolynomial (ULift.{u} (Fin m)) k))) := by
    have h2 := e.isClosedMap _ hx
    rwa [Set.image_singleton] at h2
  have hmax : (e x).asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal (e x)).mp hclosed
  obtain ⟨s, h_step_hyp_43748, h_step_hyp_39722⟩ := mvpoly_poly_ideal_eq_lem_98 k m (e x).asIdeal
    hmax
  have hlast : s.last = e x := PrimeSpectrum.ext h_step_hyp_39722
  have hspec : ∀ i, (fun j => e.symm (s j)) i ⤳ x := by
    intro i
    have h1 : s i ≤ s.last := s.strictMono.monotone (Fin.le_last i)
    have h2 : (s i) ⤳ s.last := (PrimeSpectrum.le_iff_specializes _ _).mp h1
    have h3 := h2.map e.symm.continuous
    rw [hlast, e.symm_apply_apply] at h3
    exact h3
  have hmono : ∀ i j, i < j → (fun l => e.symm (s l)) i ⤳ (fun l => e.symm (s l)) j := by
    intro i j hij
    have h1 : s i < s j := s.strictMono hij
    exact ((PrimeSpectrum.le_iff_specializes _ _).mp h1.le).map e.symm.continuous
  have hinj : Function.Injective (fun i => e.symm (s i)) := by
    intro i j hij
    exact s.strictMono.injective (e.symm.injective hij)
  have key := schemes_curves_le_of_inj_scheme_lem
    (AffineSpace (ULift.{u} (Fin m)) (Spec (CommRingCat.of k))) x s.length
    (fun i => e.symm (s i)) hspec hmono hinj
  rw [h_step_hyp_43748] at key
  exact key

theorem schemes_curves_eq_of_closed_scheme_lem_18 {k : Type u} [Field k] {m : ℕ} {Y : Scheme.{u}}
    (c : Y ⟶ AffineSpace (ULift.{u} (Fin m)) (Spec (CommRingCat.of k)))
    [AlgebraicGeometry.Etale c] (y : Y) [IsNoetherianRing (Y.presheaf.stalk y)]
    (hy : IsClosed ({y} : Set Y)) :
    ringKrullDim (Y.presheaf.stalk y) = ((m : ℕ∞) : WithBot ℕ∞) := by
  have hreg : _root_.IsRegularLocalRing
      ((AffineSpace (ULift.{u} (Fin m)) (Spec (CommRingCat.of k))).presheaf.stalk (c.base y)) :=
    schemes_curves_prop_lem_434 k (ULift.{u} (Fin m)) (c.base y)
  refine le_antisymm (schemes_curves_le_of_scheme_lem_64 c y) ?_
  have heq := schemes_curves_eq_of_scheme_lem_770 c y
  rw [heq]
  exact schemes_curves_le_of_closed_lem k m (c.base y)
    (AlgebraicGeometry.Scheme.Hom.closePoints_subset_preimage_closedPoints c hy)

end SchemesCurvesNs936
