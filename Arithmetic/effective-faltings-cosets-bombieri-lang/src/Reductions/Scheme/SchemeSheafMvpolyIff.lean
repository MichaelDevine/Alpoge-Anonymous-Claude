import Mathlib
import Reductions.Scheme.SchemePolyIdeal
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeSheafDerivation
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyEq11
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafContinuousMem
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafIdealEq15
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private theorem iff_of_scheme_lem_13 {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    {x : ↥X} (hx : x ∈ V) (f : Γ(X, V)) :
    x ∈ X.basicOpen f ↔ f ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 : hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) = x := hV.fromSpec_primeIdealOf ⟨x, hx⟩
  have h2 : (hV.primeIdealOf ⟨x, hx⟩) ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen f ↔ x ∈ X.basicOpen f := by
    show hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) ∈ X.basicOpen f ↔ _
    rw [h1]
  rw [← h2, hV.fromSpec_preimage_basicOpen]
  exact PrimeSpectrum.mem_basicOpen f _

private theorem iff_of_scheme_sheaf_lem_24 {X : Scheme.{u}} (I : X.IdealSheafData) {V : X.Opens}
    (hV : IsAffineOpen V) {x : ↥X} (hx : x ∈ V) :
    x ∈ I.support ↔ I.ideal ⟨V, hV⟩ ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hx, Scheme.mem_zeroLocus_iff]
  constructor
  · intro h f hf
    by_contra hfP
    exact h f hf ((iff_of_scheme_lem_13 hV hx f).mpr hfP)
  · intro h f hf hb
    exact (iff_of_scheme_lem_13 hV hx f).mp hb (h (SetLike.mem_coe.mp hf))

private theorem mem_of_ideal_lem_63 {R : Type u} [CommRing R] (I : Ideal R) (g : R)
    (hnzd : ∀ x : R, g * x ∈ I → x ∈ I) :
    ∀ (n : ℕ) (u : R), u * g ^ n ∈ I → u ∈ I := by
  intro n
  induction n with
  | zero =>
      intro u h
      simpa using h
  | succ n ih =>
      intro u h
      refine ih u (hnzd _ ?_)
      have e : g * (u * g ^ n) = u * g ^ (n + 1) := by ring
      rw [e]
      exact h

private theorem ideal_le_lem_11 {R : Type u} [CommRing R] (I : Ideal R) (g : R)
    (hnzd : ∀ x : R, g * x ∈ I → x ∈ I)
    (P : Ideal R) (hP : P.IsPrime) (hIP : I ≤ P) :
    ∃ Q : Ideal R, Q.IsPrime ∧ I ≤ Q ∧ Q ≤ P ∧ g ∉ Q := by
  classical
  have h1P : (1 : R) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one P).mpr h)
  let M : Submonoid R :=
    { carrier := {x : R | ∃ (u : R) (n : ℕ), u ∉ P ∧ x = u * g ^ n}
      mul_mem' := by
        rintro x y ⟨u, n, hu, rfl⟩ ⟨v, l, aux_sym_6589, rfl⟩
        refine ⟨u * v, n + l, ?_, by ring⟩
        intro h
        rcases hP.mem_or_mem h with h' | h'
        · exact hu h'
        · exact aux_sym_6589 h'
      one_mem' := ⟨1, 0, h1P, by ring⟩ }
  have hdisj : Disjoint (I : Set R) (M : Set R) := by
    rw [Set.disjoint_left]
    rintro x hxI ⟨u, n, hu, rfl⟩
    exact hu (hIP (mem_of_ideal_lem_63 I g hnzd n u hxI))
  obtain ⟨Q, hQ, hIQ, h_step_10494⟩ := Ideal.exists_le_prime_disjoint I M hdisj
  refine ⟨Q, hQ, hIQ, ?_, ?_⟩
  · intro x hx
    by_contra hxP
    exact Set.disjoint_left.mp h_step_10494 hx ⟨x, 0, hxP, by ring⟩
  · intro hg
    exact Set.disjoint_left.mp h_step_10494 hg ⟨1, 1, h1P, by ring⟩

private theorem ideal_mem_of_ring_hom_lem_3 {P A : Type u} [CommRing P] [CommRing A]
    {f : P →+* A} (hf : f.Etale) (I : Ideal P) (w : P)
    (hw : ∀ a b : P ⧸ I,
      (Ideal.Quotient.mk I) w * a = (Ideal.Quotient.mk I) w * b → a = b)
    (x : A) (hx : f w * x ∈ Ideal.map f I) : x ∈ Ideal.map f I := by
  have hg : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).Etale :=
    ideal_of_ring_hom_lem hf I
  let _ : Algebra (P ⧸ I) (A ⧸ Ideal.map f I) :=
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).toAlgebra
  have : Algebra.Etale (P ⧸ I) (A ⧸ Ideal.map f I) := hg
  have : Module.Flat (P ⧸ I) (A ⧸ Ideal.map f I) := inferInstance
  have hy : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map)
        ((Ideal.Quotient.mk I) w) * (Ideal.Quotient.mk (Ideal.map f I)) x = 0 := by
    rw [Ideal.quotientMap_mk, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have aux_sym_4595 : ((Ideal.Quotient.mk I) w) • ((Ideal.Quotient.mk (Ideal.map f I)) x)
      = (0 : A ⧸ Ideal.map f I) := by
    show (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map)
        ((Ideal.Quotient.mk I) w) * (Ideal.Quotient.mk (Ideal.map f I)) x = 0
    exact hy
  have h_step_6056 : IsSMulRegular (P ⧸ I) ((Ideal.Quotient.mk I) w) := fun a b h => hw a b h
  have hreg : IsSMulRegular (A ⧸ Ideal.map f I) ((Ideal.Quotient.mk I) w) := h_step_6056.of_flat
  have aux_sym_6647 : (Ideal.Quotient.mk (Ideal.map f I)) x = 0 := by
    refine hreg ?_
    show ((Ideal.Quotient.mk I) w) • ((Ideal.Quotient.mk (Ideal.map f I)) x)
      = ((Ideal.Quotient.mk I) w) • (0 : A ⧸ Ideal.map f I)
    rw [smul_zero]
    exact aux_sym_4595
  exact Ideal.Quotient.eq_zero_iff_mem.mp aux_sym_6647

private theorem mem_of_mvpoly_finset_lem_2 (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) {s : Fin m} (hs : s ∉ S) (r : MvPolynomial (ULift.{u} (Fin m)) k)
    (h : MvPolynomial.X (ULift.up.{u} s) * r ∈ mvpolyIdealFinsetDef_5 k m S) :
    r ∈ mvpolyIdealFinsetDef_5 k m S := by
  classical
  obtain ⟨ψ, h_step_12616, h_step_41002⟩ :
      ∃ ψ : MvPolynomial (ULift.{u} (Fin m)) k →+* MvPolynomial (ULift.{u} (Fin m)) k,
        (∀ a : k, ψ (MvPolynomial.C a) = MvPolynomial.C a) ∧
        (∀ j : Fin m, ψ (MvPolynomial.X (ULift.up.{u} j))
          = if j ∈ S then 0 else MvPolynomial.X (ULift.up.{u} j)) := by
    refine ⟨MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : ULift.{u} (Fin m) =>
        if i.down ∈ S then (0 : MvPolynomial (ULift.{u} (Fin m)) k)
        else MvPolynomial.X i), ?_, ?_⟩
    · intro a
      simp
    · intro j
      simp
  have aux_sym_5181 : mvpolyIdealFinsetDef_5 k m S ≤ RingHom.ker ψ := by
    rw [mvpoly_ideal_of_finset_lem, Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hz : ψ (MvPolynomial.X (ULift.up.{u} j)) = 0 := by
      rw [h_step_41002 j]
      exact if_pos (Finset.mem_coe.mp hj)
    exact SetLike.mem_coe.mpr (RingHom.mem_ker.mpr hz)
  have key : (Ideal.Quotient.mk (mvpolyIdealFinsetDef_5 k m S)).comp ψ
      = Ideal.Quotient.mk (mvpolyIdealFinsetDef_5 k m S) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, h_step_12616]
    · intro i
      obtain ⟨j⟩ := i
      rw [RingHom.comp_apply, h_step_41002 j]
      by_cases hi : j ∈ S
      · rw [if_pos hi, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (mvpoly_mem_of_finset_lem k m S hi)).symm
      · rw [if_neg hi]
  have h0 : ψ (MvPolynomial.X (ULift.up.{u} s) * r) = 0 :=
    RingHom.mem_ker.mp (aux_sym_5181 h)
  rw [map_mul, h_step_41002 s, if_neg hs] at h0
  have h_step_46345 : (MvPolynomial.X (ULift.up.{u} s) : MvPolynomial (ULift.{u} (Fin m)) k) ≠ 0 :=
    MvPolynomial.X_ne_zero _
  have h_step_10311 : ψ r = 0 := by
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 h_step_46345
    · exact h1
  have hfin := DFunLike.congr_fun key r
  rw [RingHom.comp_apply, h_step_10311, map_zero] at hfin
  exact Ideal.Quotient.eq_zero_iff_mem.mp hfin.symm

private theorem of_scheme_sheaf_lem_304 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {V : X.Opens} (hV : IsAffineOpen V) {m : ℕ}
    (c : AuxNs4495 p V m) (Z D : X.IdealSheafData) (S : Finset (Fin m)) (s : Fin m)
    (hs : s ∉ S) (aux_sym_5944 : schemeSheafComapDef_13 Z V = c.finsetDef_119 S)
    (hD : schemeSheafComapDef_13 D V = c.finsetDef_119 {s})
    (ξ : ↥X) (h_step_27327 : ξ ∈ V) (h_step_19607 : ξ ∈ Z.support) (h_step_12037 : ξ ∈ D.support)
    (aux_sym_2099 : ∀ η : ↥X, η ∈ Z.support → ξ ∈ closure ({η} : Set ↥X) → η ∈ D.support) : False := by
  classical
  have h_step_5212 : Ideal.map c.ringHomDef_81 (mvpolyIdealFinsetDef_5 k m S) = Z.ideal ⟨V, hV⟩ :=
    c.ideal_eq_of_sheaf_finset_lem_2 hV Z S aux_sym_5944
  have hID : Ideal.map c.ringHomDef_81 (mvpolyIdealFinsetDef_5 k m {s}) = D.ideal ⟨V, hV⟩ :=
    c.ideal_eq_of_sheaf_finset_lem_2 hV D {s} hD
  have h_step_55850 : D.ideal ⟨V, hV⟩ = Ideal.span {c.aux_sym_271 s} := by
    rw [← hID, mvpoly_ideal_of_finset_lem, Finset.coe_singleton, Set.image_singleton, Ideal.map_span,
      Set.image_singleton, c.mvpoly_eq_lem_43]
  have hnzd : ∀ x : Γ(X, V), c.aux_sym_271 s * x ∈ Z.ideal ⟨V, hV⟩ → x ∈ Z.ideal ⟨V, hV⟩ := by
    intro x hx
    rw [← h_step_5212] at hx ⊢
    refine ideal_mem_of_ring_hom_lem_3 (c.aux_lem_1957 hV) (mvpolyIdealFinsetDef_5 k m S)
      (MvPolynomial.X (ULift.up.{u} s)) ?_ x ?_
    · intro A B hAB
      obtain ⟨A', rfl⟩ := Ideal.Quotient.mk_surjective A
      obtain ⟨B', rfl⟩ := Ideal.Quotient.mk_surjective B
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at hAB
      exact Ideal.Quotient.eq.mpr (mem_of_mvpoly_finset_lem_2 k m S hs (A' - B') hAB)
    · rw [c.mvpoly_eq_lem_43]
      exact hx
  have hIP : Z.ideal ⟨V, hV⟩ ≤ (hV.primeIdealOf ⟨ξ, h_step_27327⟩).asIdeal :=
    (iff_of_scheme_sheaf_lem_24 Z hV h_step_27327).mp h_step_19607
  obtain ⟨Q, hQp, hIQ, hQP, h_step_16691⟩ :=
    ideal_le_lem_11 (Z.ideal ⟨V, hV⟩) (c.aux_sym_271 s) hnzd
      (hV.primeIdealOf ⟨ξ, h_step_27327⟩).asIdeal (hV.primeIdealOf ⟨ξ, h_step_27327⟩).isPrime hIP
  obtain ⟨q, h_step_3981⟩ : ∃ q : PrimeSpectrum Γ(X, V), q.asIdeal = Q := ⟨⟨Q, hQp⟩, rfl⟩
  have hrange : hV.fromSpec.base q ∈ V := by
    have h0 : hV.fromSpec.base q ∈ Set.range ⇑hV.fromSpec.base := ⟨q, rfl⟩
    rw [hV.range_fromSpec] at h0
    exact h0
  have h_step_52439 : hV.primeIdealOf ⟨hV.fromSpec.base q, hrange⟩ = q := by
    apply hV.fromSpec.isOpenEmbedding.injective
    rw [hV.fromSpec_primeIdealOf]
  have h_step_569 : hV.fromSpec.base q ∈ Z.support := by
    rw [iff_of_scheme_sheaf_lem_24 Z hV hrange, h_step_52439, h_step_3981]
    exact hIQ
  have hspec : ξ ∈ closure ({hV.fromSpec.base q} : Set ↥X) := by
    have hle : q.asIdeal ≤ (hV.primeIdealOf ⟨ξ, h_step_27327⟩).asIdeal := by
      rw [h_step_3981]
      exact hQP
    have h1 : q ⤳ hV.primeIdealOf ⟨ξ, h_step_27327⟩ := (PrimeSpectrum.le_iff_specializes _ _).mp hle
    have h2 := h1.map hV.fromSpec.base.hom.continuous
    rw [hV.fromSpec_primeIdealOf] at h2
    exact specializes_iff_mem_closure.mp h2
  have h_step_15859 := aux_sym_2099 _ h_step_569 hspec
  rw [iff_of_scheme_sheaf_lem_24 D hV hrange, h_step_52439, h_step_55850, h_step_3981] at h_step_15859
  exact h_step_16691 (h_step_15859 (Ideal.mem_span_singleton_self _))

private theorem of_finset_lem_261 (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme)
    (hC : C ∈ aux_decl_433 T.boundary J) (i : Fin T.boundary.length) (hi : i ∉ J)
    (hsub : C ⊆ ((T.boundary.get i).support : Set ↥T.scheme)) : False := by
  classical
  obtain ⟨hirr, h_step_30178, hmax⟩ := hC
  have h_step_46238 : IsIrreducible C := hirr
  have hclosed : IsClosed C :=
    of_scheme_sheaf_lem_82 (sheafFinsetListDef T.boundary J) h_step_46238 h_step_30178 hmax
  have hgen : closure ({h_step_46238.genericPoint} : Set ↥T.scheme) = C := by
    have h : closure ({h_step_46238.genericPoint} : Set ↥T.scheme) = closure C :=
      h_step_46238.genericPoint_closure_eq
    rw [h, hclosed.closure_eq]
  have h_step_14742 : h_step_46238.genericPoint ∈ C := IsGenericPoint.mem hgen
  have h_step_50789 : h_step_46238.genericPoint ∈ (sheafFinsetListDef T.boundary J).support := h_step_30178 h_step_14742
  have h_step_19458 : h_step_46238.genericPoint ∈ (T.boundary.get i).support := hsub h_step_14742
  obtain ⟨U, h_step_5759, m, c, a, hinj, hnone, hsome⟩ := hT.aux_sym_2968.2 h_step_46238.genericPoint
  obtain ⟨V, hV0, h_step_20132, hVU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.scheme.isBasis_affineOpens h_step_5759
  have hV : IsAffineOpen V := hV0
  have key : ∀ j : Fin T.boundary.length, h_step_46238.genericPoint ∈ (T.boundary.get j).support →
      ∃ t : Fin m, a (j : ℕ) = some t ∧
        schemeSheafComapDef_13 (T.boundary.get j) V = (c.aux_decl_105 hVU).finsetDef_119 {t} := by
    intro j hj
    cases hA : a (j : ℕ) with
    | none =>
        exfalso
        have h1 : schemeSheafComapDef_13 (T.boundary[(j : ℕ)]'j.isLt) U = ⊤ := hnone (j : ℕ) j.isLt hA
        have h2 : schemeSheafComapDef_13 (T.boundary.get j) U = ⊤ := by
          rw [List.get_eq_getElem]
          exact h1
        exact of_scheme_sheaf_lem_19 (T.boundary.get j) U h2
          h_step_46238.genericPoint h_step_5759 hj
    | some t =>
        refine ⟨t, rfl, ?_⟩
        have h1 : schemeSheafComapDef_13 (T.boundary[(j : ℕ)]'j.isLt) U = c.finsetDef_119 {t} :=
          hsome (j : ℕ) j.isLt t hA
        have h2 : schemeSheafComapDef_13 (T.boundary.get j) U = c.finsetDef_119 {t} := by
          rw [List.get_eq_getElem]
          exact h1
        exact eq_of_sheaf_finset_lem_3 hVU c (T.boundary.get j) {t} h2
  have h_step_52093 : ∀ j ∈ J, h_step_46238.genericPoint ∈ (T.boundary.get j).support := by
    intro j hj
    refine Scheme.IdealSheafData.support_antitone ?_ h_step_50789
    rw [i_sup_eq_of_sheaf_finset_lem]
    exact le_biSup T.boundary.get hj
  obtain ⟨aux_sym_2891, hsi, h_step_44711⟩ := key i h_step_19458
  obtain ⟨S, h_step_50922⟩ :
      ∃ S : Finset (Fin m), ∀ t : Fin m, t ∈ S ↔ ∃ j ∈ J, a (j : ℕ) = some t :=
    ⟨Finset.univ.filter (fun t : Fin m => ∃ j ∈ J, a (j : ℕ) = some t), by
      intro t
      simp⟩
  have h_step_46303 : aux_sym_2891 ∉ S := by
    intro hmem
    obtain ⟨j, hj, haj⟩ := (h_step_50922 aux_sym_2891).mp hmem
    have aux_sym_1515 : (i : ℕ) = (j : ℕ) := hinj (i : ℕ) i.isLt (j : ℕ) j.isLt aux_sym_2891 hsi haj
    have hij : i = j := Fin.eq_of_val_eq aux_sym_1515
    exact hi (by rw [hij]; exact hj)
  have h_step_14523 : schemeSheafComapDef_13 (sheafFinsetListDef T.boundary J) V = (c.aux_decl_105 hVU).finsetDef_119 S := by
    have aux_sym_6026 : schemeSheafComapDef_13 (sheafFinsetListDef T.boundary J) V
        = ⨆ j ∈ J, schemeSheafComapDef_13 (T.boundary.get j) V := by
      rw [i_sup_eq_of_sheaf_finset_lem]
      exact SchemeSheafNs8.i_sup_eq_of_scheme_sheaf_lem V T.boundary.get J
    have hcb : (c.aux_decl_105 hVU).finsetDef_119 S = ⨆ t ∈ S, (c.aux_decl_105 hVU).finsetDef_119 {t} :=
      SchemeSheafNs8.i_sup_eq_of_scheme_finset_lem T.aux_sym_535 V m (c.aux_decl_105 hVU) S
    rw [aux_sym_6026, hcb]
    refine le_antisymm (iSup₂_le fun j hj => ?_) (iSup₂_le fun t ht => ?_)
    · obtain ⟨t, hat, hres⟩ := key j (h_step_52093 j hj)
      rw [hres]
      exact le_biSup (fun t : Fin m => (c.aux_decl_105 hVU).finsetDef_119 {t})
        ((h_step_50922 t).mpr ⟨j, hj, hat⟩)
    · obtain ⟨j, hj, hat⟩ := (h_step_50922 t).mp ht
      obtain ⟨t', h_step_41739, hres⟩ := key j (h_step_52093 j hj)
      have h_step_36891 : t = t' := Option.some.inj (hat.symm.trans h_step_41739)
      rw [h_step_36891, ← hres]
      exact le_biSup (fun j : Fin T.boundary.length => schemeSheafComapDef_13 (T.boundary.get j) V) hj
  refine of_scheme_sheaf_lem_304 hV (c.aux_decl_105 hVU) (sheafFinsetListDef T.boundary J) (T.boundary.get i)
    S aux_sym_2891 h_step_46303 h_step_14523 h_step_44711 h_step_46238.genericPoint h_step_20132 h_step_50789 h_step_19458 ?_
  intro η h_step_569 h_step_19461
  have h_step_26754 : IsIrreducible (closure ({η} : Set ↥T.scheme)) := isIrreducible_singleton.closure
  have hs1 : C ⊆ closure ({η} : Set ↥T.scheme) := by
    rw [← hgen]
    exact closure_minimal (Set.singleton_subset_iff.mpr h_step_19461) isClosed_closure
  have aux_sym_4074 : closure ({η} : Set ↥T.scheme)
      ⊆ ((sheafFinsetListDef T.boundary J).support : Set ↥T.scheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr h_step_569)
      (sheafFinsetListDef T.boundary J).support.2
  have heq : closure ({η} : Set ↥T.scheme) = C := hmax _ h_step_26754 hs1 aux_sym_4074
  have h_step_31853 : η ∈ C := by
    rw [← heq]
    exact subset_closure (Set.mem_singleton η)
  exact hsub h_step_31853

theorem aux_sym_3488 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ C ∈ aux_decl_433 T.boundary J,
        ∀ (i : Fin T.boundary.length),
          C ⊆ ((T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J := by
  intro T hT J C hC i
  constructor
  · intro hsub
    by_contra hi
    exact of_finset_lem_261 T hT J C hC i hi hsub
  · intro hi x hx
    have hle : T.boundary.get i ≤ sheafFinsetListDef T.boundary J := by
      rw [i_sup_eq_of_sheaf_finset_lem]
      exact le_biSup T.boundary.get hi
    exact Scheme.IdealSheafData.support_antitone hle (hC.2.1 hx)

end AuxNs6572

end
