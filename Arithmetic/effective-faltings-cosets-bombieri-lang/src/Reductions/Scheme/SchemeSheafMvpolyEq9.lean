import Mathlib
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal22
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Derivation.DerivationMvpolySubmoduleMem
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheafMvpolyEq5
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheaf5

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem ideal_eq_of_scheme_lem_6 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (s : Set Γ(X, U)) (hcov : ∀ x ∈ U, ∃ g ∈ s, x ∈ X.basicOpen g) :
    Ideal.span s = ⊤ := by
  by_contra aux_sym_8036
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ aux_sym_8036
  have hmp : m.IsPrime := hm.isPrime
  have hx : hU.fromSpec.base (⟨m, hmp⟩ : PrimeSpectrum Γ(X, U)) ∈ U := by
    have hr : hU.fromSpec.base (⟨m, hmp⟩ : PrimeSpectrum Γ(X, U))
        ∈ Set.range hU.fromSpec.base := ⟨_, rfl⟩
    rw [hU.range_fromSpec] at hr
    exact hr
  obtain ⟨g, hgs, hg⟩ := hcov _ hx
  have hmem : (⟨m, hmp⟩ : PrimeSpectrum Γ(X, U)) ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen g := hg
  rw [hU.fromSpec_preimage_basicOpen] at hmem
  have hnot : g ∉ m := hmem
  exact hnot (hle (Ideal.subset_span hgs))

private theorem eq_of_scheme_sheaf_lem_364 {X : Scheme.{u}} (I J : X.IdealSheafData)
    (V W : X.affineOpens) (h : (W : X.Opens) ≤ (V : X.Opens)) (hIJ : I.ideal V = J.ideal V) :
    I.ideal W = J.ideal W := by
  have e : (W : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (V : X.Opens) := by simpa using h
  have h1 := Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 I (𝟙 X) V W e
  have h2 := Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 J (𝟙 X) V W e
  rw [Scheme.IdealSheafData.comap_id] at h1 h2
  rw [h1, h2, hIJ]

private theorem mem_of_scheme_ideal_lem_4 {X : Scheme.{u}} (U : X.affineOpens)
    (g : Γ(X, U.1)) (h_step_23998 : Ideal Γ(X, U.1)) (s : Γ(X, U.1))
    (hs : (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom s ∈
        Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom h_step_23998) :
    ∃ n : ℕ, g ^ n * s ∈ h_step_23998 := by
  let h_step_32302 : Algebra Γ(X, U.1) Γ(X, X.basicOpen g) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom.toAlgebra
  have hloc : IsLocalization.Away g Γ(X, X.basicOpen g) := U.2.isLocalization_basicOpen g
  have hmem : algebraMap Γ(X, U.1) Γ(X, X.basicOpen g) s ∈
      Ideal.map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen g)) h_step_23998 := hs
  obtain ⟨⟨⟨y, hy⟩, mm⟩, h_step_12015⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (M := Submonoid.powers g)
      (S := Γ(X, X.basicOpen g))).mp hmem
  have h_step_23724 : algebraMap Γ(X, U.1) Γ(X, X.basicOpen g) (s * (mm : Γ(X, U.1)))
      = algebraMap Γ(X, U.1) Γ(X, X.basicOpen g) y := by
    rw [map_mul]
    exact h_step_12015
  obtain ⟨cc, hcc⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers g) Γ(X, X.basicOpen g)).mp h_step_23724
  obtain ⟨n₁, hn₁⟩ := (Submonoid.mem_powers_iff (cc : Γ(X, U.1)) g).mp cc.2
  obtain ⟨n₂, hn₂⟩ := (Submonoid.mem_powers_iff (mm : Γ(X, U.1)) g).mp mm.2
  refine ⟨n₁ + n₂, ?_⟩
  have hrw : g ^ (n₁ + n₂) * s = (cc : Γ(X, U.1)) * (s * (mm : Γ(X, U.1))) := by
    rw [pow_add, hn₁, hn₂]; ring
  rw [hrw, hcc]
  exact Ideal.mul_mem_left _ _ hy

private theorem le_of_scheme_sheaf_lem_10 {X : Scheme.{u}} (I J : X.IdealSheafData)
    (h : ∀ x : ↥X, ∃ V : X.affineOpens, x ∈ (V : X.Opens) ∧ I.ideal V = J.ideal V)
    (U : X.affineOpens) : I.ideal U ≤ J.ideal U := by
  intro s hs
  have h_step_26873 : Ideal.span {g : Γ(X, U.1) | ∃ n : ℕ, g ^ n * s ∈ J.ideal U} = ⊤ := by
    refine ideal_eq_of_scheme_lem_6 U.2 _ ?_
    intro x hx
    obtain ⟨V, hxV, hIJ⟩ := h x
    obtain ⟨g, hgV, hxg⟩ := U.2.exists_basicOpen_le (⟨x, hxV⟩ : ↥(V : X.Opens)) hx
    have h_step_7033 : I.ideal (X.affineBasicOpen g) = J.ideal (X.affineBasicOpen g) :=
      eq_of_scheme_sheaf_lem_364 I J V (X.affineBasicOpen g) hgV hIJ
    have hres : (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom s ∈
        Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom (J.ideal U) := by
      rw [J.map_ideal_basicOpen U g, ← h_step_7033, ← I.map_ideal_basicOpen U g]
      exact Ideal.mem_map_of_mem _ hs
    obtain ⟨n, hn⟩ := mem_of_scheme_ideal_lem_4 U g (J.ideal U) s hres
    exact ⟨g, ⟨n, hn⟩, hxg⟩
  obtain ⟨K, hK⟩ : ∃ K : Ideal Γ(X, U.1), ∀ a : Γ(X, U.1), a ∈ K ↔ a * s ∈ J.ideal U := by
    refine ⟨Submodule.comap (LinearMap.toSpanSingleton Γ(X, U.1) Γ(X, U.1) s) (J.ideal U),
      fun a => ?_⟩
    simp [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hsub : Ideal.span {g : Γ(X, U.1) | ∃ n : ℕ, g ^ n * s ∈ J.ideal U} ≤ K.radical := by
    refine Ideal.span_le.mpr ?_
    rintro g ⟨n, hn⟩
    exact Ideal.mem_radical_iff.mpr ⟨n, (hK _).mpr hn⟩
  have htop : K.radical = ⊤ := by
    rw [eq_top_iff, ← h_step_26873]
    exact hsub
  have h1 : (1 : Γ(X, U.1)) ∈ K.radical := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h1
  have aux_sym_3753 : (1 : Γ(X, U.1)) ∈ K := by simpa using hn
  simpa using (hK 1).mp aux_sym_3753

private theorem eq_of_scheme_sheaf_lem_272 {X : Scheme.{u}} (I J : X.IdealSheafData)
    (h : ∀ x : ↥X, ∃ V : X.affineOpens, x ∈ (V : X.Opens) ∧ I.ideal V = J.ideal V) : I = J := by
  have h1 : ∀ U : X.affineOpens, I.ideal U ≤ J.ideal U := fun U =>
    le_of_scheme_sheaf_lem_10 I J h U
  have h2 : ∀ U : X.affineOpens, J.ideal U ≤ I.ideal U := by
    refine fun U => le_of_scheme_sheaf_lem_10 J I (fun x => ?_) U
    obtain ⟨V, hV, hIJ⟩ := h x
    exact ⟨V, hV, hIJ.symm⟩
  exact le_antisymm h1 h2

private theorem scheme_eq_lem_67 (k L : Type u) [Field k] [Field L]
    {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of L))
    (φ : CommRingCat.of k ⟶ CommRingCat.of L) (W : Y.Opens) :
    schemeRingHomDef_31 k (q ≫ Spec.map φ) W = (schemeRingHomDef_31 L q W).comp φ.hom := by
  have h1 : (q ≫ Spec.map φ).appLE ⊤ W (le_of_scheme_lem_19 k (q ≫ Spec.map φ) W)
      = ((Spec.map φ).appTop ≫ q.appTop) ≫
          Y.presheaf.map (homOfLE (le_of_scheme_lem_19 L q W)).op := rfl
  have h2 : (Spec.map φ).appTop ≫ q.appLE ⊤ W (le_of_scheme_lem_19 L q W)
      = ((Spec.map φ).appTop ≫ q.appTop) ≫
          Y.presheaf.map (homOfLE (le_of_scheme_lem_19 L q W)).op :=
    (Category.assoc _ _ _).symm
  have happ : (q ≫ Spec.map φ).appLE ⊤ W (le_of_scheme_lem_19 k (q ≫ Spec.map φ) W)
      = (Spec.map φ).appTop ≫ q.appLE ⊤ W (le_of_scheme_lem_19 L q W) := h1.trans h2.symm
  have key : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (q ≫ Spec.map φ).appLE ⊤ W (le_of_scheme_lem_19 k (q ≫ Spec.map φ) W)
      = φ ≫ ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫
          q.appLE ⊤ W (le_of_scheme_lem_19 L q W)) := by
    rw [happ, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality φ, Category.assoc]
  ext a
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom key) a

private theorem comap_eq_of_scheme_sheaf_lem_25 {k L : Type u} [Field k] [Field L]
    {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth p]
    {q : Y ⟶ Spec (CommRingCat.of L)} [AlgebraicGeometry.Smooth q] {f : Y ⟶ X}
    {φ : CommRingCat.of k ⟶ CommRingCat.of L} (hsq : IsPullback q f (Spec.map φ) p)
    (I : X.IdealSheafData) (y : ↥Y) :
    ∃ V : Y.affineOpens, y ∈ (V : Y.Opens) ∧
      (schemeSheafDef_53 L q (I.comap f)).ideal V
        = ((schemeSheafDef_53 k p I).comap f).ideal V := by
  obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := aux_lem_10964 p (f.base y)
  obtain ⟨V, hVU, c', h_step_24819, hyV, h_step_40667⟩ :=
    le_of_scheme_lem_20 hsq c y hxU
  refine ⟨⟨V, h_step_24819⟩, hyV, ?_⟩
  have h_step_31253 : DecidableEq (ULift.{u} (Fin m)) := Classical.decEq _
  let h_step_33068 : Algebra k L := φ.hom.toAlgebra
  let h_step_26969 : Algebra k Γ(X, U) := schemeDef_172 k p U
  let h_step_38804 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  let h_step_26580 : Algebra L Γ(Y, V) := schemeDef_172 L q V
  let h_step_53423 : Algebra (MvPolynomial (ULift.{u} (Fin m)) L) Γ(Y, V) := c'.algebra
  let h_step_15808 : Algebra k Γ(Y, V) := ((schemeRingHomDef_31 L q V).comp φ.hom).toAlgebra
  have aux_sym_6470 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.aux_lem_406
  have aux_sym_1948 : IsScalarTower L (MvPolynomial (ULift.{u} (Fin m)) L) Γ(Y, V) := c'.aux_lem_406
  have h_step_15158 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.mvpoly_lem_263 hU
  have h_step_47150 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) L) Γ(Y, V) :=
    c'.mvpoly_lem_263 h_step_24819
  have h_step_55133 : IsScalarTower k L Γ(Y, V) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_22252 : ∀ a : k, (f.appLE U V hVU).hom (algebraMap k Γ(X, U) a)
      = algebraMap k Γ(Y, V) a := by
    intro a
    show (f.appLE U V hVU).hom (schemeRingHomDef_31 k p U a)
      = schemeRingHomDef_31 L q V (φ.hom a)
    rw [eq_of_scheme_lem_78 k p f U V hVU a, ← hsq.w,
      scheme_eq_lem_67 k L q φ V]
    rfl
  let ψ : Γ(X, U) →ₐ[k] Γ(Y, V) := AlgHom.mk (f.appLE U V hVU).hom h_step_22252
  have hψ : ∀ i : ULift.{u} (Fin m),
      ψ (AuxNs1605.aux_sym_271 k (ULift.{u} (Fin m)) Γ(X, U) i)
        = AuxNs1605.aux_sym_271 L (ULift.{u} (Fin m)) Γ(Y, V) i := by
    rintro ⟨j⟩
    have h1 : AuxNs1605.aux_sym_271 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) = c.aux_sym_271 j :=
      c.aux_eq_lem_10288 j
    have h2 : AuxNs1605.aux_sym_271 L (ULift.{u} (Fin m)) Γ(Y, V) (ULift.up j) = c'.aux_sym_271 j :=
      c'.aux_eq_lem_10288 j
    rw [h1, h2]
    show (f.appLE U V hVU).hom (c.aux_sym_271 j) = c'.aux_sym_271 j
    exact (h_step_40667 j).symm
  have key := DerivationMvpolyNs37.ideal_eq_lem_30 k L (ULift.{u} (Fin m)) Γ(X, U) Γ(Y, V) ψ hψ
      (I.ideal ⟨U, hU⟩)
  have h_step_42848 : (I.comap f).ideal ⟨V, h_step_24819⟩
      = Ideal.map (f.appLE U V hVU).hom (I.ideal ⟨U, hU⟩) :=
    Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 I f ⟨U, hU⟩ ⟨V, h_step_24819⟩ hVU
  have h_step_23242 : ((schemeSheafDef_53 k p I).comap f).ideal ⟨V, h_step_24819⟩
      = Ideal.map (f.appLE U V hVU).hom ((schemeSheafDef_53 k p I).ideal ⟨U, hU⟩) :=
    Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 (schemeSheafDef_53 k p I) f ⟨U, hU⟩
      ⟨V, h_step_24819⟩ hVU
  rw [eq_of_scheme_sheaf_lem_120, h_step_42848, h_step_23242, eq_of_scheme_sheaf_lem_120]
  exact key.symm

theorem scheme_comap_of_sheaf_lem_20 {k L : Type u} [Field k] [Field L]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of L) (I : X.IdealSheafData) :
    schemeSheafDef_53 L (pullback.snd p (Spec.map φ))
        (I.comap (pullback.fst p (Spec.map φ))) =
      (schemeSheafDef_53 k p I).comap (pullback.fst p (Spec.map φ)) :=
  eq_of_scheme_sheaf_lem_272 _ _ fun y =>
    comap_eq_of_scheme_sheaf_lem_25 (scheme_lem_60 p φ) I y

theorem scheme_comap_of_sheaf_lem_16 {k L : Type u} [Field k] [Field L]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of L) (r : ℕ) (I : X.IdealSheafData) :
    schemeSheafDef_58 L (pullback.snd p (Spec.map φ)) r
        (I.comap (pullback.fst p (Spec.map φ))) =
      (schemeSheafDef_58 k p r I).comap (pullback.fst p (Spec.map φ)) := by
  induction r with
  | zero => rfl
  | succ n ih =>
      rw [eq_of_scheme_sheaf_lem_148, eq_of_scheme_sheaf_lem_148, ih,
        scheme_comap_of_sheaf_lem_20 p φ (schemeSheafDef_58 k p n I)]

theorem scheme_comap_of_sheaf_lem_23 {k L : Type u} [Field k] [Field L]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of L) (m : ℕ) (I : X.IdealSheafData) :
    sheafDef_2 L (pullback.snd p (Spec.map φ))
        (I.comap (pullback.fst p (Spec.map φ))) m =
      (sheafDef_2 k p I m).comap (pullback.fst p (Spec.map φ)) := by
  rw [eq_of_sheaf_lem_46, eq_of_sheaf_lem_46, scheme_comap_of_sheaf_lem_16]

theorem scheme_comap_of_sheaf_lem_18 {k L : Type u} [Field k] [Field L] [CharZero k]
    [CharZero L] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (φ : CommRingCat.of k ⟶ CommRingCat.of L)
    (I : X.IdealSheafData) (m : ℕ) :
    aux_sym_2398 (I.comap (pullback.fst p (Spec.map φ))) m =
      (pullback.fst p (Spec.map φ)).base ⁻¹' aux_sym_2398 I m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [eq_of_sheaf_lem_53, eq_of_sheaf_lem_53, Set.preimage_univ]
  · rw [← eq_of_scheme_sheaf_lem_42 L (pullback.snd p (Spec.map φ))
        (I.comap (pullback.fst p (Spec.map φ))) hm,
      ← eq_of_scheme_sheaf_lem_42 k p I hm,
      scheme_comap_of_sheaf_lem_16 p φ (m - 1) I]
    ext y
    simp

theorem scheme_comap_of_sheaf_lem_17 {k L : Type u} [Field k] [Field L] [CharZero k]
    [CharZero L] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (φ : CommRingCat.of k ⟶ CommRingCat.of L)
    (I : X.IdealSheafData) (y : ↥(pullback p (Spec.map φ))) :
    aux_sym_9990 (I.comap (pullback.fst p (Spec.map φ))) y =
      aux_sym_9990 I ((pullback.fst p (Spec.map φ)).base y) := by
  refine ENat.eq_of_forall_natCast_le_iff ?_
  intro n
  have h := scheme_comap_of_sheaf_lem_18 p φ I n
  have hy := Set.ext_iff.mp h y
  simpa [iff_of_sheaf_lem_16, Set.mem_preimage] using hy

end AuxNs6572
