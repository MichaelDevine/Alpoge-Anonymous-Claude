import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.MvPolynomial.MvpolyIdealLocalRing
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeSheafDerivation
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Derivation.DerivationKaehlerSubmoduleMem3
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Derivation.DerivationSubmoduleIdeal
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AuxNs6572

theorem subset_of_scheme_sheaf_lem_15 {X : Scheme.{u}} (Z I : X.IdealSheafData) (m : ℕ)
    (h : I ≤ Z ^ m) : (Z.support : Set X) ⊆ aux_sym_2398 I m := by
  intro x hx
  rw [local_ring_iff_of_sheaf_lem_3]
  have h1 : sheafIdealDef I x ≤ sheafIdealDef (Z ^ m) x := le_of_sheaf_lem_7 h x
  rw [eq_of_sheaf_lem_35] at h1
  refine h1.trans (Ideal.pow_right_mono ?_ m)
  exact (local_ring_iff_of_sheaf_lem Z x).mp hx

private theorem iff_of_scheme_sheaf_lem_12 {X : Scheme.{u}} (I : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (x : U) :
    (x : X) ∈ I.support ↔ I.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf x).asIdeal := by
  have := hU.isLocalization_stalk x
  rw [local_ring_iff_of_sheaf_lem, ideal_eq_of_sheaf_lem_2 I (x : X) ⟨U, hU⟩ x.2]
  constructor
  · intro hle y hy
    have h2 : (X.presheaf.germ U (x : X) x.2).hom y ∈
        IsLocalRing.maximalIdeal ↑(X.presheaf.stalk (x : X)) := hle (Ideal.mem_map_of_mem _ hy)
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (X.presheaf.stalk (x : X)) (hU.primeIdealOf x).asIdeal y).mp h2
  · intro hle
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (X.presheaf.stalk (x : X)) (hU.primeIdealOf x).asIdeal y).mpr (hle hy)

private theorem eq_of_scheme_lem_105 {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (q : PrimeSpectrum Γ(X, U)) : ∃ x : U, hU.primeIdealOf x = q := by
  have hmem : hU.fromSpec.base q ∈ U := by
    have h1 : hU.fromSpec.base q ∈ Set.range hU.fromSpec.base := ⟨q, rfl⟩
    rw [hU.range_fromSpec] at h1
    exact h1
  refine ⟨⟨hU.fromSpec.base q, hmem⟩, ?_⟩
  have hinj : Function.Injective hU.fromSpec.base := hU.fromSpec.isOpenEmbedding.injective
  apply hinj
  exact hU.fromSpec_primeIdealOf ⟨hU.fromSpec.base q, hmem⟩

private theorem of_scheme_lem_517 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (g : Γ(X, U)) (x : U) (hxg : (x : X) ∈ X.basicOpen g) :
    g ∉ (hU.primeIdealOf x).asIdeal := by
  have := hU.isLocalization_stalk x
  have hunit : IsUnit ((X.presheaf.germ U (x : X) x.2).hom g) :=
    (X.mem_basicOpen g (x : X) x.2).mp hxg
  intro hmem
  have h2 := (IsLocalization.AtPrime.to_map_mem_maximal_iff
    (X.presheaf.stalk (x : X)) (hU.primeIdealOf x).asIdeal g).mpr hmem
  exact (IsLocalRing.mem_maximalIdeal _).mp h2 hunit

private theorem le_of_scheme_sheaf_lem_68 {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (Z J : X.IdealSheafData) (h_step_3470 : (Z.ideal ⟨U, hU⟩).IsRadical)
    (hsupp : ∀ x : X, x ∈ Z.support → x ∈ U → x ∈ J.support) :
    J.ideal ⟨U, hU⟩ ≤ Z.ideal ⟨U, hU⟩ := by
  have h_step_17129 : (Z.ideal ⟨U, hU⟩).radical = Z.ideal ⟨U, hU⟩ := h_step_3470.radical
  rw [← h_step_17129, Ideal.radical_eq_sInf]
  refine le_sInf ?_
  rintro q ⟨aux_sym_1386, aux_sym_5010⟩
  obtain ⟨x, hxq⟩ := eq_of_scheme_lem_105 hU ⟨q, aux_sym_5010⟩
  have h_step_36770 : (hU.primeIdealOf x).asIdeal = q := congrArg PrimeSpectrum.asIdeal hxq
  have h_step_48475 : (x : X) ∈ Z.support := by
    refine (iff_of_scheme_sheaf_lem_12 Z hU x).mpr ?_
    rw [h_step_36770]
    exact aux_sym_1386
  have hxJ := hsupp (x : X) h_step_48475 x.2
  have hfin := (iff_of_scheme_sheaf_lem_12 J hU x).mp hxJ
  rw [h_step_36770] at hfin
  exact hfin

private theorem eq_of_scheme_sheaf_lem_153 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : X.affineOpens) (hW : ∀ y : X, y ∈ W.1 → y ∉ Z.support) : Z.ideal W = ⊤ := by
  by_contra aux_sym_8036
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ aux_sym_8036
  have : P.IsPrime := hP.isPrime
  obtain ⟨x, hxq⟩ := eq_of_scheme_lem_105 W.2 ⟨P, hP.isPrime⟩
  have h_step_36770 : (W.2.primeIdealOf x).asIdeal = P := congrArg PrimeSpectrum.asIdeal hxq
  refine hW (x : X) x.2 ?_
  refine (iff_of_scheme_sheaf_lem_12 Z W.2 x).mpr ?_
  rw [h_step_36770]
  exact hle

private theorem le_of_scheme_sheaf_lem_57 {X : Scheme.{u}} (Z I : X.IdealSheafData) (m : ℕ)
    (hloc : ∀ (V : X.affineOpens) (x : X), x ∈ V.1 →
      ∃ g : Γ(X, V.1), x ∈ X.basicOpen g ∧
        I.ideal (X.affineBasicOpen g) ≤ Z.ideal (X.affineBasicOpen g) ^ m) :
    I ≤ Z ^ m := by
  have key : ∀ V : X.affineOpens, I.ideal V ≤ (Z ^ m).ideal V := by
    intro V
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
    intro a ha
    by_contra hcon
    have hcol : ((Z.ideal V) ^ m).colon (Ideal.span {a}) ≠ ⊤ := by
      intro htop
      have h1 : (1 : Γ(X, V.1)) ∈ ((Z.ideal V) ^ m).colon (Ideal.span {a}) := by
        rw [htop]; exact Submodule.mem_top
      have h2 := Submodule.mem_colon.mp h1 a (Ideal.mem_span_singleton_self a)
      rw [smul_eq_mul, one_mul] at h2
      exact hcon h2
    obtain ⟨P, hP, h_step_39703⟩ := Ideal.exists_le_maximal _ hcol
    have : P.IsPrime := hP.isPrime
    obtain ⟨x, hxq⟩ := eq_of_scheme_lem_105 V.2 ⟨P, hP.isPrime⟩
    have h_step_36770 : (V.2.primeIdealOf x).asIdeal = P := congrArg PrimeSpectrum.asIdeal hxq
    obtain ⟨g, hxg, h_step_2978⟩ := hloc V (x : X) x.2
    have h_step_12339 : g ∉ P := by
      have hg := of_scheme_lem_517 V.2 g x hxg
      rw [h_step_36770] at hg
      exact hg
    let _ : Algebra Γ(X, V.1) Γ(X, X.basicOpen g) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom.toAlgebra
    have : IsLocalization.Away g Γ(X, X.basicOpen g) := V.2.isLocalization_basicOpen g
    have hI : Ideal.map (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) (I.ideal V) =
        I.ideal (X.affineBasicOpen g) := I.map_ideal_basicOpen V g
    have aux_sym_5944 : Ideal.map (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) (Z.ideal V) =
        Z.ideal (X.affineBasicOpen g) := Z.map_ideal_basicOpen V g
    have hmem : (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) a ∈
        Ideal.map (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) ((Z.ideal V) ^ m) := by
      rw [Ideal.map_pow, aux_sym_5944]
      exact h_step_2978 (hI ▸ Ideal.mem_map_of_mem _ ha)
    rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g)] at hmem
    obtain ⟨⟨aux_sym_1749, aux_sym_10448⟩, heq⟩ := hmem
    rw [← map_mul] at heq
    obtain ⟨tm, hct⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers g)
      Γ(X, X.basicOpen g)).mp heq
    have h_step_33645 : ((tm : Γ(X, V.1)) * (aux_sym_10448 : Γ(X, V.1))) * a ∈ (Z.ideal V) ^ m := by
      have h3 : ((tm : Γ(X, V.1)) * (aux_sym_10448 : Γ(X, V.1))) * a
          = (tm : Γ(X, V.1)) * (a * (aux_sym_10448 : Γ(X, V.1))) := by ring
      rw [h3, hct]
      exact Ideal.mul_mem_left _ _ aux_sym_1749.2
    have h_step_6703 : ((tm : Γ(X, V.1)) * (aux_sym_10448 : Γ(X, V.1))) ∈
        ((Z.ideal V) ^ m).colon (Ideal.span {a}) := by
      refine Submodule.mem_colon.mpr ?_
      intro q hq
      obtain ⟨cc, rfl⟩ := Ideal.mem_span_singleton'.mp hq
      have h4 : ((tm : Γ(X, V.1)) * (aux_sym_10448 : Γ(X, V.1))) • (cc * a)
          = cc * (((tm : Γ(X, V.1)) * (aux_sym_10448 : Γ(X, V.1))) * a) := by
        rw [smul_eq_mul]; ring
      rw [h4]
      exact Ideal.mul_mem_left _ _ h_step_33645
    obtain ⟨i, hi⟩ := tm.2
    obtain ⟨j, hj⟩ := aux_sym_10448.2
    have aux_sym_1270 : (tm : Γ(X, V.1)) * (aux_sym_10448 : Γ(X, V.1)) = g ^ (i + j) := by
      rw [← hi, ← hj, pow_add]
    have h_step_7877 : g ^ (i + j) ∈ P := aux_sym_1270 ▸ h_step_39703 h_step_6703
    exact h_step_12339 (hP.isPrime.mem_of_pow_mem _ h_step_7877)
  exact key

private theorem aux_lem_29015 (k : Type*) [Field k] [CharZero k]
    (R : Type*) [CommRing R] [Algebra k R] {r : ℕ} (hr : 1 ≤ r) : IsUnit ((r : ℕ) : R) := by
  have h0 : ((r : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ((r : ℕ) : R) = algebraMap k R ((r : ℕ) : k) := (map_natCast (algebraMap k R) r).symm
  rw [h1]
  exact IsUnit.map (algebraMap k R) (IsUnit.mk0 ((r : ℕ) : k) h0)

theorem of_scheme_sheaf_lem_164 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : AuxNs4495 p U n) (Z : X.IdealSheafData) (S : Finset (Fin n))
    (h : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) :
    (Z.ideal ⟨U, hU⟩).IsRadical := by
  classical
  have aux_sym_5060 : Ideal.map c.ringHomDef_81 (mvpolyIdealFinsetDef_5 k n S) = Z.ideal ⟨U, hU⟩ :=
    c.ideal_eq_of_sheaf_finset_lem_2 hU Z S h
  have hg := ideal_of_mvpoly_ring_hom_lem k n S c.ringHomDef_81 (c.aux_lem_1957 hU)
    (Z.ideal ⟨U, hU⟩) aux_sym_5060.symm
  let _ : Algebra (mvpolyDef_194 k (n - S.card)) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
    RingHom.toAlgebra
      (((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)).comp c.ringHomDef_81).comp (mvpolyAlgHomFinsetDef_3 k n S).toRingHom)
  have : Algebra.Etale (mvpolyDef_194 k (n - S.card)) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) := hg
  have h_step_23599 : IsReduced (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) := by
    refine isReduced_ofLocalizationMaximal _ ?_
    intro q hq
    have : q.IsPrime := hq.isPrime
    have := localization_of_ideal_lem_6 k (n - S.card)
      (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) q
    have : IsDomain (Localization.AtPrime q) := inferInstance
    exact ⟨fun x hx => hx.eq_zero⟩
  exact (Ideal.isRadical_iff_quotient_reduced _).mpr h_step_23599

theorem le_of_scheme_sheaf_lem_64 {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {U : X.Opens}
    (hU : IsAffineOpen U) {n : ℕ} (c : AuxNs4495 p U n) (Z : X.IdealSheafData)
    (S : Finset (Fin n)) (h : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (m : ℕ)
    (I : X.IdealSheafData)
    (h_step_26621 : ∀ x : X, x ∈ Z.support → x ∈ U → x ∈ aux_sym_2398 I m) :
    I.ideal ⟨U, hU⟩ ≤ Z.ideal ⟨U, hU⟩ ^ m := by
  classical
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    rw [pow_zero, Ideal.one_eq_top]
    exact le_top
  let h_step_12892 : Algebra k Γ(X, U) := schemeDef_172 k p U
  let aux_sym_5476 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
  have h_step_7012 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.aux_lem_406
  have h_step_22195 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
    c.mvpoly_lem_263 hU
  let xs : {i : Fin n // i ∈ S} → Γ(X, U) := fun i => c.aux_sym_271 i.1
  let aux_sym_9779 : {i : Fin n // i ∈ S} → Derivation k Γ(X, U) Γ(X, U) :=
    fun i => AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up i.1)
  have hD : ∀ i j : {i : Fin n // i ∈ S}, aux_sym_9779 i (xs j) = if i = j then 1 else 0 := by
    intro i j
    show (AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up i.1))
        (c.aux_sym_271 j.1) = if i = j then 1 else 0
    rw [← c.aux_eq_lem_10288 j.1, AuxNs1605.aux_eq_lem_6856]
    have hiff : (ULift.up.{u} i.1 = ULift.up.{u} j.1) ↔ i = j := by
      constructor
      · intro hh
        exact Subtype.ext (congrArg ULift.down hh)
      · intro hh
        rw [hh]
    by_cases hij : i = j
    · rw [if_pos (hiff.mpr hij), if_pos hij]
    · rw [if_neg (fun hh => hij (hiff.mp hh)), if_neg hij]
  have hrange : Set.range xs = c.aux_sym_271 '' (S : Set (Fin n)) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, i.2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  have h_step_26873 : Ideal.span (Set.range xs) = Z.ideal ⟨U, hU⟩ := by
    rw [hrange, c.ideal_eq_of_sheaf_finset_lem hU Z S h]
  have hunit : ∀ r : ℕ, 1 ≤ r → IsUnit ((r : ℕ) : Γ(X, U)) := by
    intro r hr
    exact aux_lem_29015 k Γ(X, U) hr
  have hbase : idealDef_43 k (m - 1) (I.ideal ⟨U, hU⟩) ≤ Z.ideal ⟨U, hU⟩ := by
    have h1 : (schemeSheafDef_58 k p (m - 1) I).ideal ⟨U, hU⟩ ≤ Z.ideal ⟨U, hU⟩ := by
      refine le_of_scheme_sheaf_lem_68 hU Z (schemeSheafDef_58 k p (m - 1) I)
        (of_scheme_sheaf_lem_164 p hU c Z S h) ?_
      intro y hy hyU
      have h2 : ((schemeSheafDef_58 k p (m - 1) I).support : Set X) = aux_sym_2398 I m :=
        eq_of_scheme_sheaf_lem_42 k p I hm
      have h3 : y ∈ aux_sym_2398 I m := h_step_26621 y hy hyU
      rw [← h2] at h3
      exact h3
    calc idealDef_43 k (m - 1) (I.ideal ⟨U, hU⟩)
        = (schemeSheafDef_58 k p (m - 1) I).ideal ⟨U, hU⟩ :=
          (of_scheme_sheaf_lem_181 k p (m - 1) I ⟨U, hU⟩).symm
      _ ≤ Z.ideal ⟨U, hU⟩ := h1
  have key : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      idealDef_43 k (m - j) (I.ideal ⟨U, hU⟩) ≤ Z.ideal ⟨U, hU⟩ ^ j := by
    intro j
    induction j with
    | zero => intro hj; exact absurd hj (by omega)
    | succ j ih =>
      intro _ hjm
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · subst hj0
        simpa using hbase
      · intro f hf
        have h_step_35617 : f ∈ idealDef_43 k (m - j) (I.ideal ⟨U, hU⟩) :=
          le_of_ideal_lem_86 k (show m - (j + 1) ≤ m - j by omega) _ hf
        have h_step_44254 : f ∈ Z.ideal ⟨U, hU⟩ ^ j := ih hj0 (by omega) h_step_35617
        have aux_sym_7270 : ∀ i : {i : Fin n // i ∈ S}, (aux_sym_9779 i) f ∈ Z.ideal ⟨U, hU⟩ ^ j := by
          intro i
          refine ih hj0 (by omega) ?_
          have h4 : (aux_sym_9779 i) f ∈ idealDef_67 k (idealDef_43 k (m - (j + 1)) (I.ideal ⟨U, hU⟩)) :=
            mem_of_derivation_ideal_lem_9 k _ (aux_sym_9779 i) hf
          rw [← eq_of_ideal_lem_29] at h4
          exact le_of_ideal_lem_86 k (show m - (j + 1) + 1 ≤ m - j by omega) _ h4
        have hf' : f ∈ Ideal.span (Set.range xs) ^ j := by rw [h_step_26873]; exact h_step_44254
        have h_step_36738 : ∀ i : {i : Fin n // i ∈ S}, (aux_sym_9779 i) f ∈ Ideal.span (Set.range xs) ^ j := by
          intro i
          rw [h_step_26873]
          exact aux_sym_7270 i
        have hres := ideal_mem_of_derivation_lem_6 k xs aux_sym_9779 hD (hunit j hj0) hf' h_step_36738
        rw [h_step_26873] at hres
        exact hres
  have hfin := key m hm le_rfl
  rw [Nat.sub_self, eq_of_ideal_lem_76] at hfin
  exact hfin

theorem le_of_scheme_sheaf_lem_81 {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z I : X.IdealSheafData)
    (m : ℕ)
    (h_step_206 : ∀ x : X, x ∈ Z.support →
      ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : AuxNs4495 p U n) (S : Finset (Fin n)),
        schemeSheafComapDef_13 Z U = c.finsetDef_119 S)
    (h_step_26621 : (Z.support : Set X) ⊆ aux_sym_2398 I m) :
    I ≤ Z ^ m := by
  refine le_of_scheme_sheaf_lem_57 Z I m ?_
  intro V x hx
  by_cases h_step_48475 : x ∈ Z.support
  · obtain ⟨U, hxU, n, c, S, hS⟩ := h_step_206 x h_step_48475
    obtain ⟨g, hgU, hxg⟩ := V.2.exists_basicOpen_le (⟨x, hxU⟩ : U) hx
    refine ⟨g, hxg, ?_⟩
    have h_step_45073 : IsAffineOpen (X.basicOpen g) := V.2.basicOpen g
    have h_step_20090 : schemeSheafComapDef_13 Z (X.basicOpen g) = (c.aux_decl_105 hgU).finsetDef_119 S :=
      eq_of_sheaf_finset_lem_3 hgU c Z S hS
    exact le_of_scheme_sheaf_lem_64 p h_step_45073 (c.aux_decl_105 hgU) Z S h_step_20090 m I
      (fun y hy _ => h_step_26621 hy)
  · have h_step_40015 : IsOpen ((Z.support : Set X)ᶜ) := Z.support.2.isOpen_compl
    have h_step_30220 : x ∈ (⟨(Z.support : Set X)ᶜ, h_step_40015⟩ : X.Opens) := h_step_48475
    obtain ⟨g, h_step_30068, hxg⟩ :=
      V.2.exists_basicOpen_le (⟨x, h_step_30220⟩ : (⟨(Z.support : Set X)ᶜ, h_step_40015⟩ : X.Opens)) hx
    refine ⟨g, hxg, ?_⟩
    have htop : Z.ideal (X.affineBasicOpen g) = ⊤ := by
      refine eq_of_scheme_sheaf_lem_153 Z (X.affineBasicOpen g) ?_
      intro y hy
      have hy' : y ∈ X.basicOpen g := hy
      exact h_step_30068 hy'
    rw [htop, ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top]
    exact le_top

theorem le_of_scheme_sheaf_lem_56 {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z I : X.IdealSheafData)
    (E : List X.IdealSheafData) (hE : AuxNs3933 p Z E) (m : ℕ)
    (h_step_26621 : (Z.support : Set X) ⊆ aux_sym_2398 I m) :
    I ≤ Z ^ m := by
  refine le_of_scheme_sheaf_lem_81 p Z I m ?_ h_step_26621
  unfold AuxNs3933 at hE
  intro x hx
  obtain ⟨U, hxU, n, c, _, S, _, _, _, aux_sym_5944⟩ := hE x hx
  exact ⟨U, hxU, n, c, S, aux_sym_5944⟩

theorem iff_of_scheme_sheaf_lem_21 {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z I : X.IdealSheafData)
    (E : List X.IdealSheafData) (hE : AuxNs3933 p Z E) (m : ℕ) :
    I ≤ Z ^ m ↔ (Z.support : Set X) ⊆ aux_sym_2398 I m :=
  ⟨fun h => subset_of_scheme_sheaf_lem_15 Z I m h,
   fun h => le_of_scheme_sheaf_lem_56 p Z I E hE m h⟩

end AuxNs6572
