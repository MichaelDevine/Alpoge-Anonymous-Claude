import Mathlib
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Derivation.DerivationKaehlerSubmoduleMem3
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafMvpolyEq11
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafKaehlerEq
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Derivation.DerivationSubmoduleIdeal2

universe u

open AlgebraicGeometry CategoryTheory

namespace AuxNs6572

private theorem prod_eq_of_scheme_sheaf_lem_2 {X : Scheme.{u}} (g : ℕ → X.IdealSheafData) (l : List ℕ)
    (U : X.affineOpens) :
    ((l.map g).prod).ideal U = (l.map (fun j => (g j).ideal U)).prod := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.prod_nil, Scheme.IdealSheafData.one_eq_top,
        Scheme.IdealSheafData.ideal_top]
      exact Ideal.one_eq_top.symm
  | cons a t ih =>
      have hmul : ((g a) * (t.map g).prod).ideal U
          = (g a).ideal U * ((t.map g).prod).ideal U := by
        simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, hmul, ih]

private theorem ideal_finset_eq_of_ring_hom_lem {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : ℕ → Ideal R) (n : ℕ) :
    Ideal.map φ (∏ j ∈ Finset.range n, g j) = ∏ j ∈ Finset.range n, Ideal.map φ (g j) :=
  map_prod (Ideal.mapHom φ) g (Finset.range n)

private theorem ideal_eq_of_ring_hom_lem_4 (k : Type u) [CommRing k] {R S : Type u}
    [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (φ : R →+* S) (J : Ideal R) (m : ℕ)
    (c : ℕ → ℕ)
    (h : ∀ j : ℕ, Ideal.map φ (idealDef_43 k j J) = idealDef_43 k j (Ideal.map φ J)) :
    Ideal.map φ (idealFinsetProdDef_2 k J m c) = idealFinsetProdDef_2 k (Ideal.map φ J) m c := by
  rw [finset_prod_eq_of_ideal_lem_2, finset_prod_eq_of_ideal_lem_2, ideal_finset_eq_of_ring_hom_lem]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Ideal.map_pow, h j]

private theorem ideal_eq_of_ring_hom_lem_3 (k : Type u) [CommRing k] {R S : Type u}
    [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (φ : R →+* S) (J : Ideal R) (m s : ℕ)
    (h : ∀ j : ℕ, Ideal.map φ (idealDef_43 k j J) = idealDef_43 k j (Ideal.map φ J)) :
    Ideal.map φ (auxDef_710 k J m s) = auxDef_710 k (Ideal.map φ J) m s := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    refine (iff_of_ideal_lem_29 k J m s _).mpr ?_
    intro c hc
    rw [← Ideal.map_le_iff_le_comap, ideal_eq_of_ring_hom_lem_4 k φ J m c h]
    exact le_of_ideal_lem_28 k (Ideal.map φ J) m s c hc
  · refine (iff_of_ideal_lem_29 k (Ideal.map φ J) m s _).mpr ?_
    intro c hc
    rw [← ideal_eq_of_ring_hom_lem_4 k φ J m c h]
    exact Ideal.map_mono (le_of_ideal_lem_28 k J m s c hc)

private theorem le_of_ideal_lem_53 (k : Type u) [CommRing k] {S : Type u}
    [CommRing S] [Algebra k S] (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) (t : ℕ) :
    (idealDef_43 k (m - 1) J) ^ t ≤ auxDef_710 k J m t := by
  have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have h1 : m - (m - 1) = 1 := by omega
  have hmono : idealFinsetProdDef_2 k J m (fun j => if j = m - 1 then t else 0)
      = (idealDef_43 k (m - 1) J) ^ t := by
    rw [finset_prod_eq_of_ideal_lem_2]
    refine (Finset.prod_eq_single (m - 1) (fun b _ hb => by simp [hb])
      (fun h => absurd hmem h)).trans ?_
    simp
  have hw : finsetSumDef_17 m (fun j => if j = m - 1 then t else 0) = t := by
    rw [finset_sum_eq_lem_144]
    refine (Finset.sum_eq_single (m - 1) (fun b _ hb => by simp [hb])
      (fun h => absurd hmem h)).trans ?_
    simp [h1]
  rw [← hmono]
  exact le_of_ideal_lem_28 k J m t _ (le_of_eq hw.symm)

private theorem list_prod_of_scheme_lem (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) (c : ℕ → ℕ) (U : X.affineOpens) :
    (((List.range m).map (fun j => schemeSheafDef_58 k p j I ^ (c j))).prod).ideal U =
      @idealFinsetProdDef_2 k _ _ _ (schemeDef_172 k p U.1) (I.ideal U) m c := by
  have aux_sym_5406 : ∀ (J : X.IdealSheafData) (n : ℕ), (J ^ n).ideal U = (J.ideal U) ^ n := by
    intro J n
    exact congrFun (show (J ^ n).ideal = J.ideal ^ n by
      rw [Scheme.IdealSheafData.ideal_pow]) U
  have key : ((List.range m).map
        (fun j =>
          (@idealDef_43 k _ Γ(X, U.1) _ (schemeDef_172 k p U.1) j (I.ideal U)) ^ c j)).prod
      = @idealFinsetProdDef_2 k _ Γ(X, U.1) _ (schemeDef_172 k p U.1) (I.ideal U) m c :=
    finset_list_eq_lem_5 _ m
  simp only [prod_eq_of_scheme_sheaf_lem_2, aux_sym_5406, of_scheme_sheaf_lem_181]
  exact key

private theorem ideal_of_scheme_sheaf_lem (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) :
    ∀ (U : X.affineOpens) (f : Γ(X, U.1)),
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@auxDef_710 k _ _ _ (schemeDef_172 k p U.1) (I.ideal U) m s) =
        @auxDef_710 k _ _ _ (schemeDef_172 k p (X.affineBasicOpen f).1)
          (I.ideal (X.affineBasicOpen f)) m s := by
  intro U f
  let aux_sym_1971 : Algebra k Γ(X, U.1) := schemeDef_172 k p U.1
  let h_step_55734 : Algebra k Γ(X, X.basicOpen f) := schemeDef_172 k p (X.basicOpen f)
  have hI : Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U) =
      I.ideal (X.affineBasicOpen f) := I.map_ideal_basicOpen U f
  have hd : ∀ j : ℕ,
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@idealDef_43 k _ Γ(X, U.1) _ aux_sym_1971 j (I.ideal U)) =
        @idealDef_43 k _ Γ(X, X.basicOpen f) _ h_step_55734 j
          (Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U)) := by
    intro j
    have h1 := (schemeSheafDef_58 k p j I).map_ideal_basicOpen U f
    rw [of_scheme_sheaf_lem_181, of_scheme_sheaf_lem_181] at h1
    exact h1.trans (congrArg (@idealDef_43 k _ Γ(X, X.basicOpen f) _ h_step_55734 j) hI.symm)
  have h2 := @ideal_eq_of_ring_hom_lem_3 k _ Γ(X, U.1) Γ(X, X.basicOpen f) _ _ aux_sym_1971 h_step_55734
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U) m s hd
  exact h2.trans (congrArg (fun J : Ideal Γ(X, X.basicOpen f) =>
    @auxDef_710 k _ Γ(X, X.basicOpen f) _ h_step_55734 J m s) hI)

private noncomputable def schemeSheafDef_72 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) :
    X.IdealSheafData where
  ideal U := @auxDef_710 k _ _ _ (schemeDef_172 k p U.1) (I.ideal U) m s
  map_ideal_basicOpen := ideal_of_scheme_sheaf_lem k p I m s

@[simp] theorem of_scheme_sheaf_lem_211 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m s : ℕ) (U : X.affineOpens) :
    (schemeSheafFinsetDef_3 k p I m s).ideal U =
      @auxDef_710 k _ _ _ (schemeDef_172 k p U.1) (I.ideal U) m s := by
  refine le_antisymm ?_ ?_
  · have hle : schemeSheafFinsetDef_3 k p I m s ≤ schemeSheafDef_72 k p I m s := by
      rw [finset_list_le_of_scheme_lem]
      refine iSup_le fun c => ?_
      have key : ∀ V : X.affineOpens,
          (((List.range m).map (fun j => schemeSheafDef_58 k p j I ^ (c.1 j))).prod).ideal V ≤
            (schemeSheafDef_72 k p I m s).ideal V := by
        intro V
        rw [list_prod_of_scheme_lem k p I m c.1 V]
        exact @le_of_ideal_lem_28 k _ Γ(X, V.1) _ (schemeDef_172 k p V.1)
          (I.ideal V) m s c.1 c.2
      exact key
    exact hle U
  · refine (@iff_of_ideal_lem_29 k _ Γ(X, U.1) _ (schemeDef_172 k p U.1)
      (I.ideal U) m s _).mpr ?_
    intro c hc
    rw [← list_prod_of_scheme_lem k p I m c U]
    have hmono : ((List.range m).map (fun j => schemeSheafDef_58 k p j I ^ (c j))).prod ≤
        schemeSheafFinsetDef_3 k p I m s := by
      rw [finset_list_le_of_scheme_lem]
      exact le_iSup (fun d : {d : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * d j} =>
        ((List.range m).map (fun j => schemeSheafDef_58 k p j I ^ (d.1 j))).prod) ⟨c, hc⟩
    exact hmono U

private theorem le_of_scheme_sheaf_lem_28 (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) (t : ℕ) :
    (schemeSheafDef_58 k p (m - 1) I) ^ t ≤ schemeSheafFinsetDef_3 k p I m t := by
  have h : ∀ U : X.affineOpens,
      ((schemeSheafDef_58 k p (m - 1) I) ^ t).ideal U ≤ (schemeSheafFinsetDef_3 k p I m t).ideal U := by
    intro U
    have aux_sym_5406 : ((schemeSheafDef_58 k p (m - 1) I) ^ t).ideal U
        = ((schemeSheafDef_58 k p (m - 1) I).ideal U) ^ t :=
      congrFun (show ((schemeSheafDef_58 k p (m - 1) I) ^ t).ideal
          = (schemeSheafDef_58 k p (m - 1) I).ideal ^ t by
        rw [Scheme.IdealSheafData.ideal_pow]) U
    rw [aux_sym_5406, of_scheme_sheaf_lem_181, of_scheme_sheaf_lem_211]
    exact @le_of_ideal_lem_53 k _ Γ(X, U.1) _ (schemeDef_172 k p U.1)
      (I.ideal U) m hm t
  exact h

private theorem eq_of_scheme_sheaf_lem_340 (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) :
    schemeSheafFinsetDef_3 k p I m 1 = schemeSheafDef_58 k p (m - 1) I := by
  refine le_antisymm ?_ ?_
  · have h : ∀ U : X.affineOpens,
        (schemeSheafFinsetDef_3 k p I m 1).ideal U ≤ (schemeSheafDef_58 k p (m - 1) I).ideal U := by
      intro U
      rw [of_scheme_sheaf_lem_211, of_scheme_sheaf_lem_181]
      exact @le_of_ideal_lem_71 k _ Γ(X, U.1) _ (schemeDef_172 k p U.1) (I.ideal U) m hm
    exact h
  · have h := le_of_scheme_sheaf_lem_28 k p I m hm 1
    rwa [pow_one] at h

theorem aux_sym_7929 : schemeSheafDef_36.{u} := by
  intro k _ _ _ X p _ _ I m hm hmax s
  refine le_antisymm ?_ ?_
  · have h : ∀ U : X.affineOpens,
        (schemeSheafDef_53 k p (schemeSheafFinsetDef_3 k p I m (s + 1))).ideal U ≤
          (schemeSheafFinsetDef_3 k p I m s).ideal U := by
      intro U
      rw [eq_of_scheme_sheaf_lem_120, of_scheme_sheaf_lem_211, of_scheme_sheaf_lem_211]
      exact @le_of_ideal_lem_10 k _ Γ(X, U.1) _ (schemeDef_172 k p U.1)
        (I.ideal U) m s
    exact h
  · rw [iff_of_scheme_sheaf_lem_8]
    intro x
    have h_step_26621 : aux_sym_9990 I x ≤ (m : ℕ∞) := hmax.aux_sym_10154 x
    rcases eq_or_lt_of_le h_step_26621 with heq | hlt
    · obtain ⟨U, hU, hxU, n, c, j, aux_sym_2239, -⟩ := local_ring_mem_of_sheaf_lem k p I hm x heq
      have h_step_40667 : c.aux_sym_271 j ∈ (sheafDef_2 k p I m).ideal ⟨U, hU⟩ :=
        (iff_of_sheaf_lem_14 k p I m hU c j).mp aux_sym_2239
      rw [of_sheaf_lem_38] at h_step_40667
      have hle : @auxDef_710 k _ Γ(X, U) _ (schemeDef_172 k p U) (I.ideal ⟨U, hU⟩) m s ≤
          @idealDef_67 k _ Γ(X, U) _ (schemeDef_172 k p U)
            (@auxDef_710 k _ Γ(X, U) _ (schemeDef_172 k p U)
              (I.ideal ⟨U, hU⟩) m (s + 1)) := by
        let aux_sym_1971 : Algebra k Γ(X, U) := schemeDef_172 k p U
        let aux_sym_5476 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
        have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.aux_lem_406
        have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
          c.mvpoly_lem_263 hU
        let h_step_10692 : Algebra ℚ Γ(X, U) :=
          RingHom.toAlgebra ((algebraMap k Γ(X, U)).comp (algebraMap ℚ k))
        have hδ : AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up j)
            (c.aux_sym_271 j) = 1 := by
          rw [← AuxNs4495.aux_eq_lem_10288 c j]
          exact AuxNs1605.aux_eq_lem_8308 k (ULift.{u} (Fin n)) Γ(X, U)
            (ULift.up j)
        exact le_of_derivation_ideal_lem_3 k (I.ideal ⟨U, hU⟩) m hm h_step_40667
          (AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up j)) hδ s
      rw [ideal_eq_of_sheaf_lem_2 (schemeSheafFinsetDef_3 k p I m s) x ⟨U, hU⟩ hxU,
        ideal_eq_of_sheaf_lem_2 (schemeSheafDef_53 k p (schemeSheafFinsetDef_3 k p I m (s + 1))) x ⟨U, hU⟩ hxU]
      refine Ideal.map_mono ?_
      simp only [of_scheme_sheaf_lem_211, eq_of_scheme_sheaf_lem_120]
      exact hle
    · have h_step_49108 : x ∉ (schemeSheafDef_58 k p (m - 1) I).support := by
        intro hc
        have hmem : x ∈ aux_sym_2398 I m := by
          rw [← eq_of_scheme_sheaf_lem_42 k p I hm]
          exact hc
        exact absurd ((iff_of_sheaf_lem_16 I m x).mp hmem) (not_le.mpr hlt)
      have htop : sheafIdealDef (schemeSheafDef_58 k p (m - 1) I) x = ⊤ :=
        not_not.mp fun hne2 => h_step_49108 ((iff_of_sheaf_lem_13 _ x).mpr hne2)
      have h1 : sheafIdealDef ((schemeSheafDef_58 k p (m - 1) I) ^ (s + 1)) x = ⊤ := by
        rw [eq_of_sheaf_lem_35, htop, ← Ideal.one_eq_top, one_pow]
      have h2 : sheafIdealDef (schemeSheafFinsetDef_3 k p I m (s + 1)) x ≤
          sheafIdealDef (schemeSheafDef_53 k p (schemeSheafFinsetDef_3 k p I m (s + 1))) x :=
        le_of_sheaf_lem_7 (le_of_scheme_sheaf_lem_98 k p (schemeSheafFinsetDef_3 k p I m (s + 1))) x
      have h3 : (⊤ : Ideal _) ≤
          sheafIdealDef (schemeSheafDef_53 k p (schemeSheafFinsetDef_3 k p I m (s + 1))) x := by
        rw [← h1]
        exact le_trans
          (le_of_sheaf_lem_7 (le_of_scheme_sheaf_lem_28 k p I m hm (s + 1)) x) h2
      exact le_trans le_top h3

theorem aux_sym_8083 : schemeSheafDef_10.{u} := by
  intro k _ _ _ X p _ _ I m hm hmax s hs
  have h3 : ∀ t : ℕ, schemeSheafDef_53 k p (schemeSheafFinsetDef_3 k p I m (t + 1)) = schemeSheafFinsetDef_3 k p I m t :=
    aux_sym_7929 k X p I m hm hmax
  have step : ∀ j t : ℕ, j ≤ t →
      schemeSheafDef_58 k p j (schemeSheafFinsetDef_3 k p I m t) = schemeSheafFinsetDef_3 k p I m (t - j) := by
    intro j
    induction j with
    | zero =>
        intro t _
        rw [eq_of_scheme_sheaf_lem_14, Nat.sub_zero]
    | succ n ih =>
        intro t ht
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        have hn : n ≤ t' := by omega
        have he : t' + 1 - (n + 1) = t' - n := by omega
        rw [he, of_scheme_sheaf_lem_193 k p n 1 (schemeSheafFinsetDef_3 k p I m (t' + 1)),
          eq_of_scheme_sheaf_lem_56, h3 t', ih t' hn]
  have aux_sym_5024 := step (s - 1) s (by omega)
  have aux_sym_5187 : s - (s - 1) = 1 := by omega
  rw [aux_sym_5024, aux_sym_5187, eq_of_scheme_sheaf_lem_340 k p I m hm]

theorem aux_sym_9565 :
    schemeSheafDef_43.{u} := by
  intro k _ _ _ X p _ _ I m _ _ s hs
  have key : ∀ U : X.affineOpens,
      ((schemeSheafDef_58 k p (s - 1) (schemeSheafFinsetDef_3 k p I m s)) *
          schemeSheafDef_53 k p (schemeSheafFinsetDef_3 k p I m s)).ideal U ≤
        (schemeSheafFinsetDef_3 k p I m s).ideal U := by
    intro U
    have hmul : ((schemeSheafDef_58 k p (s - 1) (schemeSheafFinsetDef_3 k p I m s)) *
          schemeSheafDef_53 k p (schemeSheafFinsetDef_3 k p I m s)).ideal U =
        (schemeSheafDef_58 k p (s - 1) (schemeSheafFinsetDef_3 k p I m s)).ideal U *
          (schemeSheafDef_53 k p (schemeSheafFinsetDef_3 k p I m s)).ideal U := by
      simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
    rw [hmul, of_scheme_sheaf_lem_181, eq_of_scheme_sheaf_lem_120, of_scheme_sheaf_lem_211]
    exact @le_of_ideal_lem_83 k _ Γ(X, U.1) _ (schemeDef_172 k p U.1) (I.ideal U) m s hs
  exact key

end AuxNs6572
