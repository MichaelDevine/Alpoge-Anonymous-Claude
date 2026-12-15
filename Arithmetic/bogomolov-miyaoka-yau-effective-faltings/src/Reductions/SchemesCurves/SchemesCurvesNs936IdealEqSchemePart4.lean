import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936ChosenSchemesCurves1244
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart13
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart32
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem ideal_eq_of_scheme_lem_104 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (s : Set Γ(X, U)) (hcov : ∀ x ∈ U, ∃ g ∈ s, x ∈ X.basicOpen g) :
    Ideal.span s = ⊤ := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ coeff_ne_zero_of_val_lem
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

private theorem schemes_curves_eq_of_ideal_scheme_lem_1068 {X : Scheme.{u}} (I J : X.IdealSheafData)
    (V W : X.affineOpens) (h : (W : X.Opens) ≤ (V : X.Opens)) (hIJ : I.ideal V = J.ideal V) :
    I.ideal W = J.ideal W := by
  have e : (W : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (V : X.Opens) := by simpa using h
  have h1 := Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 I (𝟙 X) V W e
  have h2 := Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 J (𝟙 X) V W e
  rw [Scheme.IdealSheafData.comap_id] at h1 h2
  rw [h1, h2, hIJ]

private theorem schemes_curves_mem_of_ideal_scheme_lem_38 {X : Scheme.{u}} (U : X.affineOpens)
    (g : Γ(X, U.1)) (h_ideal_hyp_72 : Ideal Γ(X, U.1)) (s : Γ(X, U.1))
    (hs : (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom s ∈
        Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom h_ideal_hyp_72) :
    ∃ n : ℕ, g ^ n * s ∈ h_ideal_hyp_72 := by
  let h_step_hyp_36604 : Algebra Γ(X, U.1) Γ(X, X.basicOpen g) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom.toAlgebra
  have hloc : IsLocalization.Away g Γ(X, X.basicOpen g) := U.2.isLocalization_basicOpen g
  have hmem : algebraMap Γ(X, U.1) Γ(X, X.basicOpen g) s ∈
      Ideal.map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen g)) h_ideal_hyp_72 := hs
  obtain ⟨⟨⟨y, hy⟩, mm⟩, h_zmod_eq_hyp_14⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (M := Submonoid.powers g)
      (S := Γ(X, X.basicOpen g))).mp hmem
  have h_step_hyp_26834 : algebraMap Γ(X, U.1) Γ(X, X.basicOpen g) (s * (mm : Γ(X, U.1)))
      = algebraMap Γ(X, U.1) Γ(X, X.basicOpen g) y := by
    rw [map_mul]
    exact h_zmod_eq_hyp_14
  obtain ⟨cc, hcc⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers g) Γ(X, X.basicOpen g)).mp h_step_hyp_26834
  obtain ⟨n₁, hn₁⟩ := (Submonoid.mem_powers_iff (cc : Γ(X, U.1)) g).mp cc.2
  obtain ⟨n₂, hn₂⟩ := (Submonoid.mem_powers_iff (mm : Γ(X, U.1)) g).mp mm.2
  refine ⟨n₁ + n₂, ?_⟩
  have hrw : g ^ (n₁ + n₂) * s = (cc : Γ(X, U.1)) * (s * (mm : Γ(X, U.1))) := by
    rw [pow_add, hn₁, hn₂]; ring
  rw [hrw, hcc]
  exact Ideal.mul_mem_left _ _ hy

private theorem schemes_curves_le_of_ideal_scheme_lem_6 {X : Scheme.{u}} (I J : X.IdealSheafData)
    (h : ∀ x : ↥X, ∃ V : X.affineOpens, x ∈ (V : X.Opens) ∧ I.ideal V = J.ideal V)
    (U : X.affineOpens) : I.ideal U ≤ J.ideal U := by
  intro s hs
  have h_mem_hyp_2074 : Ideal.span {g : Γ(X, U.1) | ∃ n : ℕ, g ^ n * s ∈ J.ideal U} = ⊤ := by
    refine ideal_eq_of_scheme_lem_104 U.2 _ ?_
    intro x hx
    obtain ⟨V, hxV, hIJ⟩ := h x
    obtain ⟨g, hgV, hxg⟩ := U.2.exists_basicOpen_le (⟨x, hxV⟩ : ↥(V : X.Opens)) hx
    have h_step_hyp_8010 : I.ideal (X.affineBasicOpen g) = J.ideal (X.affineBasicOpen g) :=
      schemes_curves_eq_of_ideal_scheme_lem_1068 I J V (X.affineBasicOpen g) hgV hIJ
    have hres : (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom s ∈
        Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom (J.ideal U) := by
      rw [J.map_ideal_basicOpen U g, ← h_step_hyp_8010, ← I.map_ideal_basicOpen U g]
      exact Ideal.mem_map_of_mem _ hs
    obtain ⟨n, hn⟩ := schemes_curves_mem_of_ideal_scheme_lem_38 U g (J.ideal U) s hres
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
    rw [eq_top_iff, ← h_mem_hyp_2074]
    exact hsub
  have h1 : (1 : Γ(X, U.1)) ∈ K.radical := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h1
  have matrix_linear_le_lem_796 : (1 : Γ(X, U.1)) ∈ K := by simpa using hn
  simpa using (hK 1).mp matrix_linear_le_lem_796

private theorem schemes_curves_eq_of_ideal_scheme_lem_788 {X : Scheme.{u}} (I J : X.IdealSheafData)
    (h : ∀ x : ↥X, ∃ V : X.affineOpens, x ∈ (V : X.Opens) ∧ I.ideal V = J.ideal V) : I = J := by
  have h1 : ∀ U : X.affineOpens, I.ideal U ≤ J.ideal U := fun U =>
    schemes_curves_le_of_ideal_scheme_lem_6 I J h U
  have h2 : ∀ U : X.affineOpens, J.ideal U ≤ I.ideal U := by
    refine fun U => schemes_curves_le_of_ideal_scheme_lem_6 J I (fun x => ?_) U
    obtain ⟨V, hV, hIJ⟩ := h x
    exact ⟨V, hV, hIJ.symm⟩
  exact le_antisymm h1 h2

private theorem schemes_curves_eq_of_scheme_lem_822 (k L : Type u) [Field k] [Field L]
    {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of L))
    (φ : CommRingCat.of k ⟶ CommRingCat.of L) (W : Y.Opens) :
    schemeDef_282 k (q ≫ Spec.map φ) W = (schemeDef_282 L q W).comp φ.hom := by
  have h1 : (q ≫ Spec.map φ).appLE ⊤ W (schemes_curves_le_of_scheme_lem_28 k (q ≫ Spec.map φ) W)
      = ((Spec.map φ).appTop ≫ q.appTop) ≫
          Y.presheaf.map (homOfLE (schemes_curves_le_of_scheme_lem_28 L q W)).op := rfl
  have h2 : (Spec.map φ).appTop ≫ q.appLE ⊤ W (schemes_curves_le_of_scheme_lem_28 L q W)
      = ((Spec.map φ).appTop ≫ q.appTop) ≫
          Y.presheaf.map (homOfLE (schemes_curves_le_of_scheme_lem_28 L q W)).op :=
    (Category.assoc _ _ _).symm
  have happ : (q ≫ Spec.map φ).appLE ⊤ W (schemes_curves_le_of_scheme_lem_28 k (q ≫ Spec.map φ) W)
      = (Spec.map φ).appTop ≫ q.appLE ⊤ W (schemes_curves_le_of_scheme_lem_28 L q W) := h1.trans h2.symm
  have key : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (q ≫ Spec.map φ).appLE ⊤ W (schemes_curves_le_of_scheme_lem_28 k (q ≫ Spec.map φ) W)
      = φ ≫ ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫
          q.appLE ⊤ W (schemes_curves_le_of_scheme_lem_28 L q W)) := by
    rw [happ, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality φ, Category.assoc]
  ext a
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom key) a

private theorem schemes_curves_mem_of_ideal_scheme_lem_4 {k L : Type u} [Field k] [Field L]
    {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth p]
    {q : Y ⟶ Spec (CommRingCat.of L)} [AlgebraicGeometry.Smooth q] {f : Y ⟶ X}
    {φ : CommRingCat.of k ⟶ CommRingCat.of L} (hsq : IsPullback q f (Spec.map φ) p)
    (I : X.IdealSheafData) (y : ↥Y) :
    ∃ V : Y.affineOpens, y ∈ (V : Y.Opens) ∧
      (idealIdealSchemeDef_22 L q (I.comap f)).ideal V
        = ((idealIdealSchemeDef_22 k p I).comap f).ideal V := by
  obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := schemes_curves_exists_of_scheme_lem_12 p (f.base y)
  obtain ⟨V, hVU, c', h_step_hyp_28078, hyV, h_step_hyp_46074⟩ :=
    schemes_curves_eq_lem_1172 hsq c y hxU
  refine ⟨⟨V, h_step_hyp_28078⟩, hyV, ?_⟩
  have h_exists_hyp_268 : DecidableEq (ULift.{u} (Fin m)) := Classical.decEq _
  let h_step_hyp_37456 : Algebra k L := φ.hom.toAlgebra
  let h_step_hyp_30556 : Algebra k Γ(X, U) := schemesCurvesDef_540 k p U
  let h_step_hyp_43924 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  let h_step_hyp_30100 : Algebra L Γ(Y, V) := schemesCurvesDef_540 L q V
  let h_step_hyp_60366 : Algebra (MvPolynomial (ULift.{u} (Fin m)) L) Γ(Y, V) := c'.algebra
  let h_step_hyp_17908 : Algebra k Γ(Y, V) := ((schemeDef_282 L q V).comp φ.hom).toAlgebra
  have artinGaloisDef_970 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.mvpoly_poly_prop_lem
  have matrix_linear_le_lem_412 : IsScalarTower L (MvPolynomial (ULift.{u} (Fin m)) L) Γ(Y, V) := c'.mvpoly_poly_prop_lem
  have h_step_hyp_17174 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.mvpoly_poly_prop_lem_322 hU
  have h_step_hyp_53258 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) L) Γ(Y, V) :=
    c'.mvpoly_poly_prop_lem_322 h_step_hyp_28078
  have h_step_hyp_62274 : IsScalarTower k L Γ(Y, V) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_hyp_25144 : ∀ a : k, (f.appLE U V hVU).hom (algebraMap k Γ(X, U) a)
      = algebraMap k Γ(Y, V) a := by
    intro a
    show (f.appLE U V hVU).hom (schemeDef_282 k p U a)
      = schemeDef_282 L q V (φ.hom a)
    rw [schemes_curves_eq_of_scheme_lem_148 k p f U V hVU a, ← hsq.w,
      schemes_curves_eq_of_scheme_lem_822 k L q φ V]
    rfl
  let ψ : Γ(X, U) →ₐ[k] Γ(Y, V) := AlgHom.mk (f.appLE U V hVU).hom h_step_hyp_25144
  have hψ : ∀ i : ULift.{u} (Fin m),
      ψ (SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin m)) Γ(X, U) i)
        = SchemesCurvesNs228.artinGaloisDef_50 L (ULift.{u} (Fin m)) Γ(Y, V) i := by
    rintro ⟨j⟩
    have h1 : SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) = c.artinGaloisDef_50 j :=
      c.schemes_curves_eq_lem_2532 j
    have h2 : SchemesCurvesNs228.artinGaloisDef_50 L (ULift.{u} (Fin m)) Γ(Y, V) (ULift.up j) = c'.artinGaloisDef_50 j :=
      c'.schemes_curves_eq_lem_2532 j
    rw [h1, h2]
    show (f.appLE U V hVU).hom (c.artinGaloisDef_50 j) = c'.artinGaloisDef_50 j
    exact (h_step_hyp_46074 j).symm
  have key := SchemesCurvesNs770.schemes_curves_prop_of_mvpoly_poly_lem_40 k L (ULift.{u} (Fin m)) Γ(X, U) Γ(Y, V) ψ hψ
      (I.ideal ⟨U, hU⟩)
  have h_step_hyp_48432 : (I.comap f).ideal ⟨V, h_step_hyp_28078⟩
      = Ideal.map (f.appLE U V hVU).hom (I.ideal ⟨U, hU⟩) :=
    Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 I f ⟨U, hU⟩ ⟨V, h_step_hyp_28078⟩ hVU
  have h_step_hyp_26300 : ((idealIdealSchemeDef_22 k p I).comap f).ideal ⟨V, h_step_hyp_28078⟩
      = Ideal.map (f.appLE U V hVU).hom ((idealIdealSchemeDef_22 k p I).ideal ⟨U, hU⟩) :=
    Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 (idealIdealSchemeDef_22 k p I) f ⟨U, hU⟩
      ⟨V, h_step_hyp_28078⟩ hVU
  rw [schemes_curves_eq_of_ideal_scheme_lem_344, h_step_hyp_48432, h_step_hyp_26300, schemes_curves_eq_of_ideal_scheme_lem_344]
  exact key.symm

theorem schemes_curves_eq_of_ideal_scheme_lem_952 {k L : Type u} [Field k] [Field L]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of L) (I : X.IdealSheafData) :
    idealIdealSchemeDef_22 L (pullback.snd p (Spec.map φ))
        (I.comap (pullback.fst p (Spec.map φ))) =
      (idealIdealSchemeDef_22 k p I).comap (pullback.fst p (Spec.map φ)) :=
  schemes_curves_eq_of_ideal_scheme_lem_788 _ _ fun y =>
    schemes_curves_mem_of_ideal_scheme_lem_4 (schemes_curves_prop_of_scheme_lem_460 p φ) I y

theorem schemes_curves_eq_of_ideal_scheme_lem_832 {k L : Type u} [Field k] [Field L]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of L) (r : ℕ) (I : X.IdealSheafData) :
    idealAbsDef_28 L (pullback.snd p (Spec.map φ)) r
        (I.comap (pullback.fst p (Spec.map φ))) =
      (idealAbsDef_28 k p r I).comap (pullback.fst p (Spec.map φ)) := by
  induction r with
  | zero => rfl
  | succ n ih =>
      rw [schemes_curves_eq_of_ideal_scheme_lem_434, schemes_curves_eq_of_ideal_scheme_lem_434, ih,
        schemes_curves_eq_of_ideal_scheme_lem_952 p φ (idealAbsDef_28 k p n I)]

theorem schemes_curves_eq_of_ideal_scheme_lem_1138 {k L : Type u} [Field k] [Field L]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of L) (m : ℕ) (I : X.IdealSheafData) :
    idealIdealDef_2 L (pullback.snd p (Spec.map φ))
        (I.comap (pullback.fst p (Spec.map φ))) m =
      (idealIdealDef_2 k p I m).comap (pullback.fst p (Spec.map φ)) := by
  rw [schemes_curves_eq_of_ideal_lem_392, schemes_curves_eq_of_ideal_lem_392, schemes_curves_eq_of_ideal_scheme_lem_832]

theorem schemes_curves_eq_of_ideal_scheme_lem_880 {k L : Type u} [Field k] [Field L] [CharZero k]
    [CharZero L] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (φ : CommRingCat.of k ⟶ CommRingCat.of L)
    (I : X.IdealSheafData) (m : ℕ) :
    IsIdealAbsIdealIffPred2 (I.comap (pullback.fst p (Spec.map φ))) m =
      (pullback.fst p (Spec.map φ)).base ⁻¹' IsIdealAbsIdealIffPred2 I m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [ideal_supp_iff_lem_2, ideal_supp_iff_lem_2, Set.preimage_univ]
  · rw [← supp_eq_of_ideal_scheme_lem_4 L (pullback.snd p (Spec.map φ))
        (I.comap (pullback.fst p (Spec.map φ))) hm,
      ← supp_eq_of_ideal_scheme_lem_4 k p I hm,
      schemes_curves_eq_of_ideal_scheme_lem_832 p φ (m - 1) I]
    ext y
    simp

theorem schemes_curves_eq_of_ideal_scheme_lem_852 {k L : Type u} [Field k] [Field L] [CharZero k]
    [CharZero L] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (φ : CommRingCat.of k ⟶ CommRingCat.of L)
    (I : X.IdealSheafData) (y : ↥(pullback p (Spec.map φ))) :
    idealIdealDef_62 (I.comap (pullback.fst p (Spec.map φ))) y =
      idealIdealDef_62 I ((pullback.fst p (Spec.map φ)).base y) := by
  refine ENat.eq_of_forall_natCast_le_iff ?_
  intro n
  have h := schemes_curves_eq_of_ideal_scheme_lem_880 p φ I n
  have hy := Set.ext_iff.mp h y
  simpa [schemes_curves_iff_of_ideal_lem_38, Set.mem_preimage] using hy

end SchemesCurvesNs936
